module

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw

import PaperLib.Analysis.Matrix.UnitarySVD
import PaperLib.InformationTheory.Entropy.SourceCoding
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Discrete Laws, Uniform Quantization, and Rényi Information Dimension

Foundational measure-theoretic infrastructure for common information dimension:
1. **Discrete probability laws and countable-support Shannon entropy**: `IsDiscreteLaw`,
   `HasFiniteDiscreteEntropy`, `PMF` bridge, product/pi additivity, pushforward contraction, and
   finite-fiber entropy bounds.
2. **Element-wise uniform quantization**: `quantize` on `EuclideanSpace ℝ ι` and `quantizeReal` on
   `ℝ`, measurability, `1 / m` error, countable range, and `IsDiscreteLaw`.
3. **Rényi information dimension and multivariate Gaussians**: `HasRenyiInfoDim` and
   `HasRenyiInfoDimReal`, uniqueness, 1D Gaussian dimension (`1` for `v > 0`, `0` for `v = 0`),
   product additivity, linear/affine quantization bounds,
   `HasRenyiInfoDim (multivariateGaussian m S) (S.rank : ℝ)`, and `[Nontrivial]` witnesses.

## Main declarations
`PaperLib.InformationTheory.IsDiscreteLaw`, `PaperLib.InformationTheory.HasFiniteDiscreteEntropy`,
`PaperLib.InformationTheory.IsDiscreteLaw.toPMF`,
`PaperLib.InformationTheory.shannonEntropy_prod_of_isDiscreteLaw`,
`PaperLib.InformationTheory.shannonEntropy_pi_of_isDiscreteLaw`,
`PaperLib.InformationTheory.shannonEntropy_map_le_of_isDiscreteLaw`,
`PaperLib.InformationTheory.shannonEntropy_le_map_add_log_card`,
`PaperLib.InformationTheory.quantize`, `PaperLib.InformationTheory.quantizeReal`,
`PaperLib.InformationTheory.measurable_quantize`,
`PaperLib.InformationTheory.abs_quantize_sub_le`,
`PaperLib.InformationTheory.countable_range_quantize`,
`PaperLib.InformationTheory.isDiscreteLaw_map_quantize`,
`PaperLib.InformationTheory.HasRenyiInfoDim`, `PaperLib.InformationTheory.HasRenyiInfoDimReal`,
`PaperLib.InformationTheory.HasRenyiInfoDim.unique`,
`PaperLib.InformationTheory.hasRenyiInfoDimReal_gaussianReal_pos`,
`PaperLib.InformationTheory.hasRenyiInfoDimReal_gaussianReal_zero`,
`PaperLib.InformationTheory.hasRenyiInfoDim_map_toLp_pi`,
`PaperLib.InformationTheory.shannonEntropy_map_linear_quantize_le`,
`PaperLib.InformationTheory.hasRenyiInfoDim_multivariateGaussian`.

## References
* A. Rényi, *On the dimension and entropy of probability distributions*, Acta Mathematica
  Academiae Scientiarum Hungaricae **10** (1959), 193–215. doi:10.1007/bf02063299.
* Y. Wu and S. Verdú, *Rényi Information Dimension: Fundamental Limits of Almost Lossless Analog
  Compression*, IEEE Transactions on Information Theory **56** (2010), no. 8, 3721–3748.
  doi:10.1109/tit.2010.2050803.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006. doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer Nature Switzerland, 2021. doi:10.1007/978-3-030-61871-1,
  ISBN 978-3-030-61871-1.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace PaperLib.InformationTheory

/-! ### 1. Discrete laws and countable-support Shannon entropy -/

section DiscreteLaw
variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace Ω]

/-- A measure `μ` is a *discrete probability law* if `∑' x, μ {x} = 1`. -/
def IsDiscreteLaw (μ : Measure α) : Prop := ∑' x : α, μ {x} = 1

/-- Definitional unfolding of `IsDiscreteLaw`. -/
lemma isDiscreteLaw_def (μ : Measure α) : IsDiscreteLaw μ = (∑' x : α, μ {x} = 1) := by rfl

/-- Equivalence characterization of `IsDiscreteLaw`. -/
@[simp, grind =] lemma isDiscreteLaw_iff {μ : Measure α} : IsDiscreteLaw μ ↔ ∑' x : α, μ {x} = 1 :=
  Iff.rfl

/-- Convert a discrete probability law `μ` into the underlying `PMF α`. -/
def IsDiscreteLaw.toPMF {μ : Measure α} (hμ : IsDiscreteLaw μ) : PMF α :=
  ⟨fun x ↦ μ {x}, CompleteLattice.summable.hasSum_iff.2 hμ⟩

/-- Pointwise evaluation of `hμ.toPMF`. -/
@[simp, grind =] lemma IsDiscreteLaw.toPMF_apply {μ : Measure α} (hμ : IsDiscreteLaw μ) (x : α) :
    hμ.toPMF x = μ {x} := by rfl

private lemma measure_countable_eq_tsum [MeasurableSingletonClass α] (μ : Measure α)
    {S : Set α} (hS : S.Countable) : μ S = ∑' x : S, μ {x.1} :=
  (tsum_measure_preimage_singleton (μ := μ) hS (f := id)
    fun x _ ↦ measurableSet_singleton x).symm

/-- On a measurable singleton space, a discrete probability law `μ` equals `hμ.toPMF.toMeasure`. -/
theorem IsDiscreteLaw.toPMF_toMeasure [MeasurableSingletonClass α] {μ : Measure α}
    [IsProbabilityMeasure μ] (hμ : IsDiscreteLaw μ) : hμ.toPMF.toMeasure = μ := by
  classical
  let p := hμ.toPMF; let S := p.support; have hSc := p.support_countable
  have hμS : μ S = 1 := (measure_countable_eq_tsum μ hSc).trans <|
    (tsum_subtype_eq_of_support_subset (f := fun x ↦ μ {x}) fun x hx ↦ by
      simpa [S, p, Function.mem_support, PMF.mem_support_iff] using hx).trans hμ
  have hμSc : μ Sᶜ = 0 := by
    rw [measure_compl hSc.measurableSet (measure_ne_top μ S), measure_univ, hμS, tsub_self]
  ext A hA; symm
  rw [← measure_inter_add_sdiff A hSc.measurableSet, show A \ S = A ∩ Sᶜ from rfl,
    measure_mono_null Set.inter_subset_right hμSc, add_zero, p.toMeasure_apply hA,
    measure_countable_eq_tsum μ (hSc.mono Set.inter_subset_right),
    show (∑' x : ↥(A ∩ S), μ {x.1}) = ∑' x : ↥(A ∩ S), A.indicator p x.1 from
      tsum_congr fun x ↦ by simp [p, x.2.1]]
  refine tsum_subtype_eq_of_support_subset (f := A.indicator p) fun x hx ↦ ?_
  rw [Function.mem_support, Set.indicator_apply] at hx; split_ifs at hx with hxA
  · exact ⟨hxA, (p.mem_support_iff x).2 hx⟩
  · exact (hx rfl).elim

/-- The measure associated to any `PMF α` is a discrete probability law. -/
theorem isDiscreteLaw_toMeasure [MeasurableSingletonClass α] (p : PMF α) :
    IsDiscreteLaw p.toMeasure := by
  rw [isDiscreteLaw_iff]; simp [p.toMeasure_apply_singleton _ (measurableSet_singleton _)]

/-- Every Dirac point mass on a measurable singleton space is a discrete probability law. -/
theorem isDiscreteLaw_dirac [MeasurableSingletonClass α] (a : α) :
    IsDiscreteLaw (Measure.dirac a) := by
  rw [← PMF.toMeasure_pure]; exact isDiscreteLaw_toMeasure (PMF.pure a)

/-- Every probability measure on a countable measurable singleton space is a discrete law. -/
theorem isDiscreteLaw_of_countable [Countable α] [MeasurableSingletonClass α] (μ : Measure α)
    [IsProbabilityMeasure μ] : IsDiscreteLaw μ := by
  rw [← μ.toPMF_toMeasure]; exact isDiscreteLaw_toMeasure μ.toPMF

/-- Any probability measure pushed forward along a map into a countable set is a discrete law. -/
theorem isDiscreteLaw_of_countable_range [MeasurableSingletonClass β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ)
    (hcnt : (Set.range f).Countable) : IsDiscreteLaw (μ.map f) := by
  rw [isDiscreteLaw_iff]
  have htsub : (∑' y : β, (μ.map f) {y}) = ∑' y : Set.range f, (μ.map f) {y.1} := by
    refine (tsum_subtype_eq_of_support_subset (f := fun y ↦ (μ.map f) {y}) fun y hy ↦ ?_).symm
    rw [Function.mem_support] at hy; by_contra hnot; apply hy
    have hpre : f ⁻¹' {y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ hnot ⟨a, ha⟩
    rw [Measure.map_apply_of_aemeasurable hf (measurableSet_singleton y), hpre, measure_empty]
  rw [htsub, ← measure_countable_eq_tsum (μ.map f) hcnt,
    Measure.map_apply_of_aemeasurable hf hcnt.measurableSet,
    show f ⁻¹' Set.range f = Set.univ from Set.eq_univ_iff_forall.mpr fun a ↦ ⟨a, rfl⟩,
    measure_univ]

/-- The pushforward of a discrete probability law along an a.e.-measurable map is discrete. -/
theorem isDiscreteLaw_map [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    {μ : Measure α} [IsProbabilityMeasure μ] (hμ : IsDiscreteLaw μ) {f : α → β}
    (hf : AEMeasurable f μ) : IsDiscreteLaw (μ.map f) := by
  rcases show ∃ g : α → β, Measurable g ∧ f =ᵐ[μ] g from ⟨hf.mk f, hf.measurable_mk, hf.ae_eq_mk⟩
    with ⟨g, hgm, hgeq⟩
  rw [Measure.map_congr hgeq, ← hμ.toPMF_toMeasure, PMF.toMeasure_map _ _ hgm]
  exact isDiscreteLaw_toMeasure (hμ.toPMF.map g)

/-- The product of two discrete probability laws is a discrete probability law. -/
theorem isDiscreteLaw_prod {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    (hμ : IsDiscreteLaw μ) (hν : IsDiscreteLaw ν) :
    IsDiscreteLaw (μ.prod ν) := by
  rw [isDiscreteLaw_iff] at hν ⊢
  have hsing (z : α × β) : (μ.prod ν) {z} = μ {z.1} * ν {z.2} := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  simp_rw [hsing, _root_.tsum_prod', ENNReal.tsum_mul_left, hν, mul_one]; exact hμ

/-- A finite product of discrete probability laws is a discrete probability law. -/
theorem isDiscreteLaw_pi {ι : Type*} [Fintype ι] {γ : ι → Type*} [∀ i, MeasurableSpace (γ i)]
    {μ : ∀ i, Measure (γ i)} [∀ i, IsProbabilityMeasure (μ i)] (hμ : ∀ i, IsDiscreteLaw (μ i)) :
    IsDiscreteLaw (Measure.pi μ) := by
  rw [isDiscreteLaw_iff]
  simp_rw [fun f : ∀ i, γ i ↦ (by rw [Measure.pi_singleton, PMF.pi_apply]; rfl :
    (Measure.pi μ) {f} = PMF.pi (fun i ↦ (hμ i).toPMF) f)]
  exact (PMF.pi fun i ↦ (hμ i).toPMF).tsum_coe

/-- `V : Ω → α` has *finite discrete entropy* under `P` if `P.map V` is discrete with `< ⊤`. -/
def HasFiniteDiscreteEntropy (V : Ω → α) (P : Measure Ω) : Prop :=
  IsDiscreteLaw (P.map V) ∧ shannonEntropy (P.map V) < ⊤

/-- Definitional unfolding of `HasFiniteDiscreteEntropy`. -/
lemma hasFiniteDiscreteEntropy_def (V : Ω → α) (P : Measure Ω) :
    HasFiniteDiscreteEntropy V P = (IsDiscreteLaw (P.map V) ∧ shannonEntropy (P.map V) < ⊤) := by
  rfl

/-- Equivalence characterization of `HasFiniteDiscreteEntropy`. -/
@[simp, grind =] lemma hasFiniteDiscreteEntropy_iff {V : Ω → α} {P : Measure Ω} :
    HasFiniteDiscreteEntropy V P ↔ IsDiscreteLaw (P.map V) ∧ shannonEntropy (P.map V) < ⊤ :=
  Iff.rfl

/-- Extract `IsDiscreteLaw (P.map V)` from `HasFiniteDiscreteEntropy V P`. -/
lemma HasFiniteDiscreteEntropy.isDiscreteLaw {V : Ω → α} {P : Measure Ω}
    (hV : HasFiniteDiscreteEntropy V P) : IsDiscreteLaw (P.map V) := hV.1

/-- Extract `shannonEntropy (P.map V) < ⊤` from `HasFiniteDiscreteEntropy V P`. -/
lemma HasFiniteDiscreteEntropy.shannonEntropy_lt_top {V : Ω → α} {P : Measure Ω}
    (hV : HasFiniteDiscreteEntropy V P) : shannonEntropy (P.map V) < ⊤ := hV.2

/-- Extract `shannonEntropy (P.map V) ≠ ⊤` from `HasFiniteDiscreteEntropy V P`. -/
lemma HasFiniteDiscreteEntropy.shannonEntropy_ne_top {V : Ω → α} {P : Measure Ω}
    (hV : HasFiniteDiscreteEntropy V P) : shannonEntropy (P.map V) ≠ ⊤ := hV.2.ne

/-- Every constant random variable under a probability measure has finite discrete entropy. -/
theorem hasFiniteDiscreteEntropy_const [MeasurableSingletonClass α] (c : α) (P : Measure Ω)
    [IsProbabilityMeasure P] : HasFiniteDiscreteEntropy (fun _ ↦ c) P := by
  rw [hasFiniteDiscreteEntropy_iff, Measure.map_const, measure_univ, one_smul]
  exact ⟨isDiscreteLaw_dirac c, by simp [shannonEntropy_dirac]⟩

/-- Every a.e.-measurable map into a finite measurable singleton space has finite entropy. -/
theorem hasFiniteDiscreteEntropy_of_finite [Finite α] [MeasurableSingletonClass α] {V : Ω → α}
    {P : Measure Ω} [IsProbabilityMeasure P] (_hV : AEMeasurable V P) :
    HasFiniteDiscreteEntropy V P := by
  let _ : Fintype α := Fintype.ofFinite α
  refine ⟨isDiscreteLaw_of_countable (P.map V), ?_⟩
  rw [shannonEntropy_eq_ofReal_shannonEntropyReal]; exact ENNReal.ofReal_lt_top
end DiscreteLaw

section CountableShannon
variable {α β : Type*}
private lemma negMulLog_le_mul_neg_log_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) :
    Real.negMulLog u ≤ u * (-Real.log v) + v - u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [hv.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hv hu_pos)
    rw [Real.log_div hv.ne' hu_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [show u * (v / u - 1) = v - u by field_simp [hu_pos.ne']] at hmul
    rw [Real.negMulLog]; linarith

/-- For a discrete probability law `μ`, `shannonEntropy μ` equals `pmfShannonEntropy hμ.toPMF`. -/
theorem shannonEntropy_eq_pmfShannonEntropy [MeasurableSpace α] {μ : Measure α}
    (hμ : IsDiscreteLaw μ) : shannonEntropy μ = pmfShannonEntropy hμ.toPMF := by
  rw [shannonEntropy_def, pmfShannonEntropy_def]
  exact tsum_congr fun x ↦ by rw [Measure.real, hμ.toPMF_apply, Real.negMulLog]

/-- Product additivity of `shannonEntropy` for discrete probability laws on arbitrary spaces. -/
theorem shannonEntropy_prod_of_isDiscreteLaw [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure ν]
    (hμ : IsDiscreteLaw μ) (hν : IsDiscreteLaw ν) :
    shannonEntropy (μ.prod ν) = shannonEntropy μ + shannonEntropy ν := by
  have hprod := isDiscreteLaw_prod hμ hν
  have hpmf : hprod.toPMF = hμ.toPMF.prod hν.toPMF := by
    ext ⟨x, y⟩; rw [hprod.toPMF_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.prod_apply, hμ.toPMF_apply, hν.toPMF_apply]
  rw [shannonEntropy_eq_pmfShannonEntropy hprod, hpmf, shannonEntropy_eq_pmfShannonEntropy hμ,
    shannonEntropy_eq_pmfShannonEntropy hν, ← pmfRenyiEntropy_one, ← pmfRenyiEntropy_one,
    ← pmfRenyiEntropy_one, pmfRenyiEntropy_prod]

private lemma map_equiv_pmf {γ δ : Type*} (e : γ ≃ δ) (p : PMF γ) (y : δ) :
    p.map e y = p (e.symm y) := by
  classical
  rw [PMF.map_apply]
  exact (tsum_eq_single (e.symm y) fun f hf ↦
    ite_eq_right_iff.mpr fun heq ↦ (hf (e.injective (by simpa using heq.symm))).elim).trans
      (by simp)

private lemma pmfShannonEntropy_pi_fin : ∀ (n : ℕ) {γ : Fin n → Type*} (p : ∀ i, PMF (γ i)),
    pmfShannonEntropy (PMF.pi p) = ∑ i : Fin n, pmfShannonEntropy (p i)
  | 0, γ, p => by
    have _ : Unique (∀ i : Fin 0, γ i) := inferInstance
    rw [show PMF.pi p = PMF.pure default from by ext f; rw [Subsingleton.elim f default,
        PMF.pure_apply_self, PMF.pi_apply, Finset.prod_eq_one]; intro i _; exact i.elim0,
      pmfShannonEntropy_pure, Finset.sum_eq_zero]; intro i _; exact i.elim0
  | n + 1, γ, p => by
    let e : (∀ i : Fin (n + 1), γ i) ≃ γ (Fin.last n) × (∀ j : Fin n, γ j.castSucc) :=
      (Fin.snocEquiv γ).symm
    have heq := pmfRenyiEntropy_map_equiv e 1 (PMF.pi p)
    rw [show (PMF.pi p).map e = (p (Fin.last n)).prod (PMF.pi fun j : Fin n ↦ p j.castSucc) by
        ext ⟨x, g⟩; rw [map_equiv_pmf, PMF.prod_apply, PMF.pi_apply, PMF.pi_apply]
        change ∏ i : Fin (n + 1), p i (Fin.snoc g x i) = _
        rw [Fin.prod_univ_castSucc]; simp [mul_comm],
      pmfRenyiEntropy_prod, pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfRenyiEntropy_one] at heq
    rw [← heq, pmfShannonEntropy_pi_fin n fun j : Fin n ↦ p j.castSucc, Fin.sum_univ_castSucc]; ring

private lemma pmfShannonEntropy_pi {ι : Type*} [Fintype ι] {γ : ι → Type*} (p : ∀ i, PMF (γ i)) :
    pmfShannonEntropy (PMF.pi p) = ∑ i : ι, pmfShannonEntropy (p i) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ev : (∀ i : ι, γ i) ≃ ∀ j : Fin (Fintype.card ι), γ (e j) := (Equiv.piCongrLeft γ e).symm
  have heq := pmfRenyiEntropy_map_equiv ev 1 (PMF.pi p)
  rw [show (PMF.pi p).map ev = PMF.pi (fun j : Fin (Fintype.card ι) ↦ p (e j)) by
        ext g; rw [map_equiv_pmf, PMF.pi_apply, PMF.pi_apply]
        rw [← e.prod_comp fun i ↦ p i (ev.symm g i)]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [ev, Equiv.piCongrLeft_apply_apply],
      pmfRenyiEntropy_one, pmfRenyiEntropy_one, pmfShannonEntropy_pi_fin] at heq
  rw [← heq]; exact e.sum_comp fun i ↦ pmfShannonEntropy (p i)

/-- Finite-indexed product additivity of `shannonEntropy` for discrete probability laws. -/
theorem shannonEntropy_pi_of_isDiscreteLaw {ι : Type*} [Fintype ι] {γ : ι → Type*}
    [∀ i, MeasurableSpace (γ i)] {μ : ∀ i, Measure (γ i)} [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i, IsDiscreteLaw (μ i)) :
    shannonEntropy (Measure.pi μ) = ∑ i : ι, shannonEntropy (μ i) := by
  have hpi := isDiscreteLaw_pi hμ
  rw [shannonEntropy_eq_pmfShannonEntropy hpi,
    show hpi.toPMF = PMF.pi (fun i ↦ (hμ i).toPMF) by
      ext f; rw [hpi.toPMF_apply, Measure.pi_singleton, PMF.pi_apply]; rfl,
    pmfShannonEntropy_pi]
  exact Finset.sum_congr rfl fun i _ ↦ (shannonEntropy_eq_pmfShannonEntropy (hμ i)).symm

private lemma tsum_pmf_swap [DecidableEq β] (p : PMF α) (f : α → β) :
    (∑' x : α, ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal)) =
      ∑' y : β, ∑' x : α,
        if y = f x then ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0 := by
  rw [tsum_comm]; exact tsum_congr fun x ↦ Eq.symm <| (tsum_eq_single (f x) fun y hy ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h hy).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)

/-- Deterministic pushforward contraction of `pmfShannonEntropy` on arbitrary types. -/
theorem pmfShannonEntropy_map_le (p : PMF α) (f : α → β) :
    pmfShannonEntropy (p.map f) ≤ pmfShannonEntropy p := by
  classical
  have hterm (y : β) : ENNReal.ofReal (-(p.map f y).toReal * Real.log (p.map f y).toReal) ≤
      ∑' x : α, if y = f x then ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0 := by
    set q := p.map f y; by_cases hq : q = 0
    · simp [hq]
    · rw [show ENNReal.ofReal (-q.toReal * Real.log q.toReal) =
          q * ENNReal.ofReal (-Real.log q.toReal) by
        rw [show -q.toReal * Real.log q.toReal = q.toReal * (-Real.log q.toReal) by ring,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]]
      conv_lhs => lhs; rw [show q = ∑' x : α, if y = f x then p x else 0 from PMF.map_apply f p y]
      rw [← ENNReal.tsum_mul_right]; refine tsum_le_tsum fun x ↦ ?_; split_ifs with hy
      · by_cases hpx : p x = 0
        · simp [hpx]
        · have hpx_le : p x ≤ q := by
            rw [show q = ∑' a : α, if y = f a then p a else 0 from PMF.map_apply f p y]
            simpa [hy] using le_tsum (fun a : α ↦ if y = f a then p a else 0) x
          have hlog_le := neg_le_neg (Real.log_le_log (ENNReal.toReal_pos hpx
            (PMF.apply_ne_top _ _)) (ENNReal.toReal_mono (PMF.apply_ne_top _ _) hpx_le))
          conv_lhs => rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top p x),
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show -(p x).toReal * Real.log (p x).toReal = (p x).toReal * (-Real.log (p x).toReal)
            by ring]; exact mul_le_mul_of_nonneg_left hlog_le ENNReal.toReal_nonneg
      · simp
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def]
  exact (tsum_le_tsum hterm).trans_eq (by convert (tsum_pmf_swap p f).symm)

/-- Pushforward contraction `H(f(X)) ≤ H(X)` for discrete probability laws. -/
theorem shannonEntropy_map_le_of_isDiscreteLaw [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {μ : Measure α}
    [IsProbabilityMeasure μ] (hμ : IsDiscreteLaw μ) {f : α → β} (hf : AEMeasurable f μ) :
    shannonEntropy (μ.map f) ≤ shannonEntropy μ := by
  rcases show ∃ g : α → β, Measurable g ∧ f =ᵐ[μ] g from ⟨hf.mk f, hf.measurable_mk, hf.ae_eq_mk⟩
    with ⟨g, hgm, hgeq⟩
  rw [Measure.map_congr hgeq, ← hμ.toPMF_toMeasure, PMF.toMeasure_map _ _ hgm,
    shannonEntropy_toMeasure, shannonEntropy_toMeasure]; exact pmfShannonEntropy_map_le hμ.toPMF g

/-- Finite-fiber entropy bound for `PMF`: if every fiber `f ⁻¹' {y}` within `p.support` has
`encard ≤ K`, then `H(p) ≤ H(p.map f) + ENNReal.ofReal (Real.log K)`. -/
theorem pmfShannonEntropy_le_map_add_log_card (p : PMF α) (f : α → β) (K : ℕ)
    (hcard : ∀ y : β, (p.support ∩ f ⁻¹' {y}).encard ≤ K) :
    pmfShannonEntropy p ≤ pmfShannonEntropy (p.map f) + ENNReal.ofReal (Real.log K) := by
  classical
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have h1K : 1 ≤ K := Nat.cast_le.mp ((Set.one_le_encard_iff_nonempty.mpr
    (⟨x₀, hx₀, rfl⟩ : (p.support ∩ f ⁻¹' {f x₀}).Nonempty)).trans (hcard (f x₀)))
  have hfiber (y : β) :
      (∑' x : α, if y = f x then ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0) ≤
        ENNReal.ofReal (-(p.map f y).toReal * Real.log (p.map f y).toReal) +
          (p.map f y) * ENNReal.ofReal (Real.log K) := by
    set q := p.map f y; by_cases hq : q = 0
    · have hzero (x : α) (hy : y = f x) : p x = 0 := le_antisymm ((by
        rw [show q = ∑' a : α, if y = f a then p a else 0 from PMF.map_apply f p y]
        simpa [hy] using le_tsum (fun a : α ↦ if y = f a then p a else 0) x : p x ≤ q).trans_eq
        hq) zero_le
      rw [tsum_eq_zero_iff.mpr fun x ↦ by split_ifs with hy <;> [simp [hzero x hy]; rfl]]
      exact zero_le
    · have hs_fin := Set.finite_of_encard_le_coe (hcard y); let s : Finset α := hs_fin.toFinset
      have hscard : s.card ≤ K := Nat.cast_le.mp <| (by
        rw [← Set.encard_coe_eq_coe_finsetCard, hs_fin.coe_toFinset] : (s.card : ℕ∞) = _).trans_le
        (hcard y)
      have hmem_s (x : α) : x ∈ s ↔ p x ≠ 0 ∧ f x = y := by simp [s, PMF.mem_support_iff]
      have hsum_s (g : α → ℝ≥0∞) (hg0 : ∀ x, p x = 0 → g x = 0) :
          (∑' x : α, if y = f x then g x else 0) = ∑ x ∈ s, g x :=
        (tsum_eq_sum fun x hx ↦ by
          split_ifs with hy
          · by_contra hgx; exact hx ((hmem_s x).2 ⟨fun hpx ↦ hgx (hg0 x hpx), hy.symm⟩)
          · rfl).trans (Finset.sum_congr rfl fun x hx ↦
            ite_eq_left_iff.mpr fun hne ↦ absurd ((hmem_s x).1 hx).2.symm hne)
      have hq_sum : q = ∑ x ∈ s, p x := by
        rw [show q = ∑' a : α, if y = f a then p a else 0 from PMF.map_apply f p y]
        exact hsum_s p fun _ h ↦ h
      have hs_ne : s.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hq_sum
        exact hq hq_sum
      have hq_pos := ENNReal.toReal_pos hq (PMF.apply_ne_top _ _)
      have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs_ne.card_pos
      have hle_real : (∑ x ∈ s, Real.negMulLog (p x).toReal) ≤
          Real.negMulLog q.toReal + q.toReal * Real.log K := by
        let v : ℝ := q.toReal / s.card
        have h1 := Finset.sum_le_sum (s := s) fun x _ ↦ negMulLog_le_mul_neg_log_add
          ENNReal.toReal_nonneg (div_pos hq_pos hs_pos) (u := (p x).toReal)
        have h2 : (∑ x ∈ s, ((p x).toReal * (-Real.log v) + v - (p x).toReal)) =
            Real.negMulLog q.toReal + q.toReal * Real.log (s.card : ℝ) := by
          have hqr : q.toReal = ∑ x ∈ s, (p x).toReal := by
            rw [hq_sum, ENNReal.toReal_sum fun x _ ↦ PMF.apply_ne_top p x]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← hqr,
            Finset.sum_const, nsmul_eq_mul]
          rw [show (s.card : ℝ) * v = q.toReal from mul_div_cancel₀ q.toReal hs_pos.ne',
            add_sub_cancel_right, show v = q.toReal / s.card from rfl,
            Real.log_div hq_pos.ne' hs_pos.ne', Real.negMulLog]; ring
        have hr2 := Real.log_le_log hs_pos (Nat.cast_le.mpr hscard); nlinarith
      rw [show (∑' x : α, if y = f x then
            ENNReal.ofReal (-(p x).toReal * Real.log (p x).toReal) else 0) =
          ENNReal.ofReal (∑ x ∈ s, Real.negMulLog (p x).toReal) by
        rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Real.negMulLog_nonneg ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one p x))]
        exact hsum_s (fun x ↦ ENNReal.ofReal (Real.negMulLog (p x).toReal)) fun x hx ↦ by simp [hx]]
      refine (ENNReal.ofReal_le_ofReal hle_real).trans ?_
      rw [ENNReal.ofReal_add (Real.negMulLog_nonneg hq_pos.le
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (p.map f) y)))
        (mul_nonneg hq_pos.le (Real.log_nonneg (Nat.one_le_cast.mpr h1K))),
        ENNReal.ofReal_mul hq_pos.le, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), Real.negMulLog]
  rw [pmfShannonEntropy_def, pmfShannonEntropy_def, tsum_pmf_swap p f]
  refine (tsum_le_tsum hfiber).trans_eq ?_
  rw [tsum_add, ENNReal.tsum_mul_right, (p.map f).tsum_coe, one_mul]

/-- **Finite-fiber Shannon entropy bound** for discrete probability laws. -/
theorem shannonEntropy_le_map_add_log_card [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] {μ : Measure α}
    [IsProbabilityMeasure μ] (hμ : IsDiscreteLaw μ) {f : α → β} (hf : AEMeasurable f μ)
    (K : ℕ) (hcard : ∀ y : β, ({x : α | μ {x} ≠ 0 ∧ f x = y}).encard ≤ K) :
    shannonEntropy μ ≤ shannonEntropy (μ.map f) + ENNReal.ofReal (Real.log K) := by
  rcases show ∃ g : α → β, Measurable g ∧ f =ᵐ[μ] g from ⟨hf.mk f, hf.measurable_mk, hf.ae_eq_mk⟩
    with ⟨g, hgm, hgeq⟩
  have hae (x : α) (hx : μ {x} ≠ 0) : f x = g x := by
    by_contra hne; exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hgeq))
  conv_lhs => rw [← hμ.toPMF_toMeasure]
  conv_rhs => rw [Measure.map_congr hgeq, ← hμ.toPMF_toMeasure, PMF.toMeasure_map _ _ hgm]
  rw [shannonEntropy_toMeasure, shannonEntropy_toMeasure]
  refine pmfShannonEntropy_le_map_add_log_card hμ.toPMF g K fun y ↦ (Set.encard_mono ?_).trans
    (hcard y)
  rintro x ⟨hx, hfx⟩
  exact ⟨by simpa [hμ.toPMF_apply] using hx, (hae x (by simpa [hμ.toPMF_apply] using hx)).trans hfx⟩
end CountableShannon

/-! ### 2. Element-wise uniform quantization -/

section Quantization

/-- Element-wise uniform quantization on `EuclideanSpace ℝ ι` at resolution `m : ℕ`. -/
def quantize {ι : Type*} (m : ℕ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if m = 0 then 0 else WithLp.toLp 2 (fun i ↦ (⌊(m : ℝ) * x i⌋ : ℝ) / m)

/-- Definitional unfolding of `quantize`. -/
lemma quantize_def {ι : Type*} (m : ℕ) (x : EuclideanSpace ℝ ι) :
    quantize m x = if m = 0 then 0 else WithLp.toLp 2 (fun i ↦ (⌊(m : ℝ) * x i⌋ : ℝ) / m) := by
  rfl

/-- Coordinatewise evaluation of `quantize m x` at index `i`. -/
@[simp, grind =] lemma quantize_apply {ι : Type*} (m : ℕ) (x : EuclideanSpace ℝ ι) (i : ι) :
    quantize m x i = if m = 0 then 0 else (⌊(m : ℝ) * x i⌋ : ℝ) / m := by
  by_cases hm : m = 0 <;> simp [quantize, hm]

/-- At resolution `0`, `quantize 0` collapses every vector to `0`. -/
@[simp] lemma quantize_zero {ι : Type*} (x : EuclideanSpace ℝ ι) : quantize 0 x = 0 := by
  ext i; simp

/-- Scalar uniform quantization on `ℝ` at resolution `m : ℕ`. -/
def quantizeReal (m : ℕ) (x : ℝ) : ℝ := if m = 0 then 0 else (⌊(m : ℝ) * x⌋ : ℝ) / m

/-- Definitional unfolding of `quantizeReal`. -/
lemma quantizeReal_def (m : ℕ) :
    quantizeReal m = fun x ↦ if m = 0 then 0 else (⌊(m : ℝ) * x⌋ : ℝ) / m := by rfl

/-- Pointwise evaluation of `quantizeReal m x`. -/
@[simp, grind =] lemma quantizeReal_apply (m : ℕ) (x : ℝ) :
    quantizeReal m x = if m = 0 then 0 else (⌊(m : ℝ) * x⌋ : ℝ) / m := by rfl

/-- At resolution `0`, `quantizeReal 0` vanishes identically. -/
lemma quantizeReal_zero (x : ℝ) : quantizeReal 0 x = 0 := by simp

/-- Each coordinate of `quantize m x` equals `quantizeReal m (x i)`. -/
lemma quantize_apply_eq_quantizeReal {ι : Type*} (m : ℕ) (x : EuclideanSpace ℝ ι) (i : ι) :
    quantize m x i = quantizeReal m (x i) := by simp

/-- Uniform quantization on `ℝ` is measurable for every `m : ℕ`. -/
@[fun_prop] lemma measurable_quantizeReal (m : ℕ) : Measurable (quantizeReal m) := by
  by_cases hm : m = 0
  · subst hm
    rw [show quantizeReal 0 = fun _ ↦ 0 from funext quantizeReal_zero]; exact measurable_const
  · rw [show quantizeReal m = fun x ↦ (⌊(m : ℝ) * x⌋ : ℝ) / m from
      funext fun x ↦ by simp [quantizeReal_apply, hm]]
    exact (measurable_from_top.comp (Int.measurable_floor.comp
      (measurable_const.mul measurable_id))).div_const (m : ℝ)

/-- Element-wise uniform quantization on `EuclideanSpace ℝ ι` is measurable for every `m : ℕ`. -/
@[fun_prop] lemma measurable_quantize {ι : Type*} (m : ℕ) :
    Measurable (quantize m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) := by
  by_cases hm : m = 0
  · subst hm; rw [show quantize 0 = fun _ ↦ 0 from funext quantize_zero]; exact measurable_const
  · rw [show (quantize m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) =
        WithLp.toLp 2 ∘ fun x i ↦ quantizeReal m (x i) from funext fun x ↦ by ext i; simp]
    exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      (measurable_quantizeReal m).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (ι → ℝ))))

/-- Half-open cell bounds for scalar uniform quantization when `0 < m`. -/
lemma quantizeReal_le_and_lt {m : ℕ} (hm : 0 < m) (x : ℝ) :
    quantizeReal m x ≤ x ∧ x < quantizeReal m x + (m : ℝ)⁻¹ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [quantizeReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne']
  exact ⟨(div_le_iff₀ hm_pos).mpr (by rw [mul_comm]; exact Int.floor_le _),
    by rw [← one_div, ← add_div, lt_div_iff₀ hm_pos, mul_comm]; exact Int.lt_floor_add_one _⟩

/-- Uniform scalar quantization error is at most `1 / m` whenever `0 < m`. -/
theorem abs_quantizeReal_sub_le {m : ℕ} (hm : 0 < m) (x : ℝ) :
    |quantizeReal m x - x| ≤ (m : ℝ)⁻¹ := by
  obtain ⟨h1, h2⟩ := quantizeReal_le_and_lt hm x
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)]; linarith

/-- Uniform coordinatewise quantization error on `EuclideanSpace ℝ ι` is at most `1 / m`. -/
theorem abs_quantize_sub_le {ι : Type*} {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ ι) (i : ι) :
    |quantize m x i - x i| ≤ (m : ℝ)⁻¹ := by
  rw [quantize_apply_eq_quantizeReal]; exact abs_quantizeReal_sub_le hm (x i)

/-- The range of `quantizeReal m` is countable for every `m : ℕ`. -/
theorem countable_range_quantizeReal (m : ℕ) : (Set.range (quantizeReal m)).Countable := by
  by_cases hm : m = 0
  · refine (Set.countable_singleton 0).mono ?_; rintro _ ⟨x, rfl⟩; simp [hm]
  · refine (Set.countable_range fun k : ℤ ↦ (k : ℝ) / m).mono ?_
    rintro _ ⟨x, rfl⟩; exact ⟨⌊(m : ℝ) * x⌋, by simp [hm]⟩

/-- For finite index types `ι`, the range of `quantize m` on `EuclideanSpace ℝ ι` is countable. -/
theorem countable_range_quantize {ι : Type*} [Finite ι] (m : ℕ) :
    (Set.range (quantize m : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)).Countable := by
  by_cases hm : m = 0
  · refine (Set.countable_singleton (0 : EuclideanSpace ℝ ι)).mono ?_
    rintro _ ⟨x, rfl⟩; simp [hm]
  · refine (Set.countable_range fun k : ι → ℤ ↦ WithLp.toLp 2 (fun i ↦ (k i : ℝ) / m)).mono ?_
    rintro _ ⟨x, rfl⟩; exact ⟨fun i ↦ ⌊(m : ℝ) * x i⌋, by simp [quantize, hm]⟩

/-- Any probability measure on `ℝ` becomes a discrete probability law under `quantizeReal m`. -/
theorem isDiscreteLaw_map_quantizeReal (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    IsDiscreteLaw (μ.map (quantizeReal m)) :=
  isDiscreteLaw_of_countable_range (measurable_quantizeReal m).aemeasurable
    (countable_range_quantizeReal m)

/-- For finite `ι`, a probability measure on `EuclideanSpace ℝ ι` is discrete under `quantize`. -/
theorem isDiscreteLaw_map_quantize {ι : Type*} [Finite ι] (μ : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure μ] (m : ℕ) : IsDiscreteLaw (μ.map (quantize m)) :=
  isDiscreteLaw_of_countable_range (measurable_quantize m).aemeasurable
    (countable_range_quantize m)

/-- Canonical measurable equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
def euclideanSpaceFinOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ where
  toEquiv := (WithLp.equiv 2 (Fin 1 → ℝ)).trans (Equiv.funUnique (Fin 1) ℝ)
  measurable_toFun := (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 (Fin 1 → ℝ))
  measurable_invFun := (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_id)

/-- Projection evaluation of `euclideanSpaceFinOneEquiv`. -/
@[simp, grind =] lemma euclideanSpaceFinOneEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanSpaceFinOneEquiv x = x 0 := by rfl

/-- Coordinatewise evaluation of `euclideanSpaceFinOneEquiv.symm`. -/
@[simp, grind =] lemma euclideanSpaceFinOneEquiv_symm_apply (r : ℝ) (i : Fin 1) :
    euclideanSpaceFinOneEquiv.symm r i = r := by rfl

/-- Scalar quantization commutes with `euclideanSpaceFinOneEquiv`. -/
lemma quantize_finOne_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    euclideanSpaceFinOneEquiv (quantize m x) = quantizeReal m (euclideanSpaceFinOneEquiv x) := by
  simp

/-- Inverse `Fin 1` equivalence commutes with quantization. -/
lemma quantize_symm_finOne_eq (m : ℕ) (r : ℝ) : quantize m (euclideanSpaceFinOneEquiv.symm r) =
    euclideanSpaceFinOneEquiv.symm (quantizeReal m r) := by ext i; fin_cases i; simp
end Quantization
/-! ### 3. Rényi information dimension and Rényi's theorem for multivariate Gaussians -/
section RenyiDimension
/-- A measure `μ` on `EuclideanSpace ℝ ι` has *Rényi information dimension* `d : ℝ` if
`H(μ.map (quantize m)).toReal / Real.log m → d` as `m → ∞`. -/
def HasRenyiInfoDim {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (d : ℝ) : Prop :=
  Filter.Tendsto (fun m : ℕ ↦ (shannonEntropy (μ.map (quantize m))).toReal / Real.log m)
    Filter.atTop (nhds d)

/-- Definitional unfolding of `HasRenyiInfoDim`. -/
lemma hasRenyiInfoDim_def {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) (d : ℝ) :
    HasRenyiInfoDim μ d = Filter.Tendsto (fun m : ℕ ↦
      (shannonEntropy (μ.map (quantize m))).toReal / Real.log m) Filter.atTop (nhds d) := by rfl

/-- Equivalence characterization of `HasRenyiInfoDim`. -/
@[simp, grind =] lemma hasRenyiInfoDim_iff {ι : Type*}
    {μ : Measure (EuclideanSpace ℝ ι)} {d : ℝ} : HasRenyiInfoDim μ d ↔ Filter.Tendsto
      (fun m : ℕ ↦ (shannonEntropy (μ.map (quantize m))).toReal / Real.log m)
        Filter.atTop (nhds d) := Iff.rfl

/-- Uniqueness of Rényi information dimension on `EuclideanSpace ℝ ι`. -/
theorem HasRenyiInfoDim.unique {ι : Type*} {μ : Measure (EuclideanSpace ℝ ι)}
    {d₁ d₂ : ℝ} (h₁ : HasRenyiInfoDim μ d₁) (h₂ : HasRenyiInfoDim μ d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- A measure `μ` on `ℝ` has *real Rényi information dimension* `d : ℝ` if
`H(μ.map (quantizeReal m)).toReal / Real.log m → d` as `m → ∞`. -/
def HasRenyiInfoDimReal (μ : Measure ℝ) (d : ℝ) : Prop :=
  Filter.Tendsto (fun m : ℕ ↦ (shannonEntropy (μ.map (quantizeReal m))).toReal / Real.log m)
    Filter.atTop (nhds d)

/-- Definitional unfolding of `HasRenyiInfoDimReal`. -/
lemma hasRenyiInfoDimReal_def (μ : Measure ℝ) (d : ℝ) : HasRenyiInfoDimReal μ d = Filter.Tendsto
    (fun m : ℕ ↦ (shannonEntropy (μ.map (quantizeReal m))).toReal / Real.log m)
      Filter.atTop (nhds d) := by rfl

/-- Equivalence characterization of `HasRenyiInfoDimReal`. -/
@[simp, grind =] lemma hasRenyiInfoDimReal_iff {μ : Measure ℝ} {d : ℝ} :
    HasRenyiInfoDimReal μ d ↔ Filter.Tendsto (fun m : ℕ ↦
      (shannonEntropy (μ.map (quantizeReal m))).toReal / Real.log m) Filter.atTop (nhds d) :=
  Iff.rfl

/-- Uniqueness of real Rényi information dimension on `ℝ`. -/
theorem HasRenyiInfoDimReal.unique {μ : Measure ℝ} {d₁ d₂ : ℝ}
    (h₁ : HasRenyiInfoDimReal μ d₁) (h₂ : HasRenyiInfoDimReal μ d₂) : d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- `HasRenyiInfoDimReal μ d` coincides with `HasRenyiInfoDim` along `euclideanSpaceFinOneEquiv`. -/
theorem hasRenyiInfoDimReal_iff_hasRenyiInfoDim_finOne (μ : Measure ℝ) (d : ℝ) :
    HasRenyiInfoDimReal μ d ↔ HasRenyiInfoDim (μ.map euclideanSpaceFinOneEquiv.symm) d := by
  have hsh (m : ℕ) : shannonEntropy ((μ.map euclideanSpaceFinOneEquiv.symm).map (quantize m)) =
      shannonEntropy (μ.map (quantizeReal m)) := by
    rw [Measure.map_map (measurable_quantize m) euclideanSpaceFinOneEquiv.symm.measurable,
      show quantize m ∘ ⇑euclideanSpaceFinOneEquiv.symm =
        ⇑euclideanSpaceFinOneEquiv.symm ∘ quantizeReal m from funext (quantize_symm_finOne_eq m),
      ← Measure.map_map euclideanSpaceFinOneEquiv.symm.measurable (measurable_quantizeReal m),
      shannonEntropy_map_equiv]
  simp only [hasRenyiInfoDimReal_iff, hasRenyiInfoDim_iff, hsh]

/-- Any Dirac point mass on `ℝ` has real Rényi information dimension `0`. -/
theorem hasRenyiInfoDimReal_dirac (a : ℝ) : HasRenyiInfoDimReal (Measure.dirac a) 0 := by
  have h0 (m : ℕ) : (shannonEntropy ((Measure.dirac a).map (quantizeReal m))).toReal / Real.log m =
      0 := by rw [Measure.map_dirac' (measurable_quantizeReal m) a, shannonEntropy_dirac]; simp
  rw [hasRenyiInfoDimReal_iff]; simp_rw [h0]; exact tendsto_const_nhds

/-- Any Dirac point mass on `EuclideanSpace ℝ ι` has Rényi information dimension `0`. -/
theorem hasRenyiInfoDim_dirac {ι : Type*} [Finite ι] (a : EuclideanSpace ℝ ι) :
    HasRenyiInfoDim (Measure.dirac a) 0 := by
  have h0 (m : ℕ) : (shannonEntropy ((Measure.dirac a).map (quantize m))).toReal / Real.log m =
      0 := by rw [Measure.map_dirac' (measurable_quantize m) a, shannonEntropy_dirac]; simp
  rw [hasRenyiInfoDim_iff]; simp_rw [h0]; exact tendsto_const_nhds

/-- A zero-variance real Gaussian has Rényi information dimension `0`. -/
theorem hasRenyiInfoDimReal_gaussianReal_zero (μ : ℝ) :
    HasRenyiInfoDimReal (gaussianReal μ 0) 0 := by
  rw [gaussianReal_zero_var]; exact hasRenyiInfoDimReal_dirac μ

private lemma tendsto_const_div_log_atTop (c : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ c / Real.log m) Filter.atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_div_log_squeeze {f g : ℕ → ℝ≥0∞} {d c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hf_fin : ∀ m, f m ≠ ⊤) (hg_fin : ∀ m, g m ≠ ⊤)
    (hlo : ∀ᶠ m in Filter.atTop, g m ≤ f m + ENNReal.ofReal c₂)
    (hhi : ∀ᶠ m in Filter.atTop, f m ≤ g m + ENNReal.ofReal c₁)
    (hlim : Filter.Tendsto (fun m : ℕ ↦ (g m).toReal / Real.log m) Filter.atTop (nhds d)) :
    Filter.Tendsto (fun m : ℕ ↦ (f m).toReal / Real.log m) Filter.atTop (nhds d) := by
  have hlo_ev : ∀ᶠ m : ℕ in Filter.atTop,
      (g m).toReal / Real.log m - c₂ / Real.log m ≤ (f m).toReal / Real.log m := by
    filter_upwards [Filter.eventually_ge_atTop 2, hlo] with m hm2 hm_le
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf_fin m, ENNReal.ofReal_ne_top⟩) hm_le
    rw [ENNReal.toReal_add (hf_fin m) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc₂] at htr
    rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith)
      (Real.log_pos (by exact_mod_cast hm2)).le
  have hhi_ev : ∀ᶠ m : ℕ in Filter.atTop,
      (f m).toReal / Real.log m ≤ (g m).toReal / Real.log m + c₁ / Real.log m := by
    filter_upwards [Filter.eventually_ge_atTop 2, hhi] with m hm2 hm_le
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hg_fin m, ENNReal.ofReal_ne_top⟩) hm_le
    rw [ENNReal.toReal_add (hg_fin m) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc₁] at htr
    rw [← add_div]; exact div_le_div_of_nonneg_right htr (Real.log_pos (by exact_mod_cast hm2)).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hlim.sub (tendsto_const_div_log_atTop c₂))
    (by simpa using hlim.add (tendsto_const_div_log_atTop c₁)) hlo_ev hhi_ev

private abbrev qCell (m : ℕ) (k : ℤ) : Set ℝ := Ico ((k : ℝ) / m) (((k : ℝ) + 1) / m)

private lemma quantizeReal_preimage_singleton {m : ℕ} (hm : 0 < m) (k : ℤ) :
    quantizeReal m ⁻¹' {(k : ℝ) / m} = qCell m k := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, qCell, Set.mem_Ico, quantizeReal_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne']
  rw [div_left_inj₀ hm_pos.ne', Int.cast_inj, Int.floor_eq_iff, ← div_le_iff₀' hm_pos,
    ← lt_div_iff₀' hm_pos]

private lemma shannonEntropy_map_quantizeReal_eq_tsum_int (ν : Measure ℝ) {m : ℕ} (hm : 0 < m) :
    shannonEntropy (ν.map (quantizeReal m)) =
      ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog (ν.real (qCell m k))) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; let f : ℤ → ℝ := fun k ↦ (k : ℝ) / m
  have hinj : Function.Injective f := fun k₁ k₂ h ↦ by
    dsimp [f] at h; rw [div_left_inj₀ hm_pos.ne', Int.cast_inj] at h; exact h
  have hsum_range (y : ℝ) : ENNReal.ofReal (Real.negMulLog ((ν.map (quantizeReal m)).real {y})) =
      ∑' k : ℤ, if f k = y then ENNReal.ofReal (Real.negMulLog (ν.real (qCell m k))) else 0 := by
    by_cases hy : ∃ k : ℤ, f k = y
    · obtain ⟨k₀, rfl⟩ := hy
      have hts : (∑' k : ℤ, if f k = f k₀ then ENNReal.ofReal (Real.negMulLog (ν.real (qCell m k)))
          else 0) = ENNReal.ofReal (Real.negMulLog (ν.real (qCell m k₀))) := (tsum_eq_single k₀
        fun k hk ↦ ite_eq_right_iff.mpr fun heq ↦ (hk (hinj heq)).elim).trans
          (by simp only [↓reduceIte])
      rw [hts, Measure.real,
        Measure.map_apply (measurable_quantizeReal m) (measurableSet_singleton _),
        quantizeReal_preimage_singleton hm k₀]; rfl
    · have hts : (∑' k : ℤ, if f k = y then ENNReal.ofReal (Real.negMulLog (ν.real (qCell m k)))
          else 0) = 0 := tsum_eq_zero_iff.mpr fun k ↦ ite_eq_right_iff.mpr fun h ↦ (hy ⟨k, h⟩).elim
      have hpre : quantizeReal m ⁻¹' {y} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        hy ⟨⌊(m : ℝ) * x⌋, by simpa [f, quantizeReal_apply, hm.ne'] using hx⟩
      rw [hts, Measure.real,
        Measure.map_apply (measurable_quantizeReal m) (measurableSet_singleton _),
        hpre, measure_empty]; simp
  rw [shannonEntropy_def]; simp_rw [hsum_range]; rw [tsum_comm]
  exact tsum_congr fun k ↦ (tsum_eq_single (f k) fun y hy ↦
    ite_eq_right_iff.mpr fun h ↦ absurd h.symm hy).trans (by simp only [↓reduceIte])

private lemma cell_partition_pairwiseDisjoint {m : ℕ} (_hm : 0 < m) :
    Pairwise fun k₁ k₂ : ℤ ↦ Disjoint (qCell m k₁) (qCell m k₂) := by
  have hlt {k₁ k₂ : ℤ} (h : k₁ < k₂) : Disjoint (qCell m k₁) (qCell m k₂) :=
    Set.Ico_disjoint_Ico.mpr <| (min_le_of_left_le <| div_le_div_of_nonneg_right
      (by exact_mod_cast Int.add_one_le_iff.mpr h) (Nat.cast_nonneg m)).trans (le_max_right _ _)
  intro k₁ k₂ hne; rcases lt_trichotomy k₁ k₂ with h | rfl | h
  exacts [hlt h, (hne rfl).elim, (hlt h).symm]

private lemma cell_partition_iUnion {m : ℕ} (hm : 0 < m) : (⋃ k : ℤ, qCell m k) = Set.univ := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; ext x
  simp only [Set.mem_iUnion, qCell, Set.mem_Ico, Set.mem_univ, iff_true]
  exact ⟨⌊(m : ℝ) * x⌋, (div_le_iff₀' hm_pos).mpr (Int.floor_le _),
    (lt_div_iff₀' hm_pos).mpr (Int.lt_floor_add_one _)⟩

private lemma tsum_nat_shift_inv_sq_le (m : ℕ) (hm : 0 < m) :
    ∑' n : ℕ, ENNReal.ofReal ((m : ℝ) / ((n : ℝ) + m) ^ 2) ≤ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [ENNReal.tsum_eq_iSup_nat]; refine iSup_le fun N ↦ ?_
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then (m : ℝ)⁻¹ else (m : ℝ) * (1 / ((n : ℝ) - 1 + m) - 1 / ((n : ℝ) + m))
  have hbound (n : ℕ) : (m : ℝ) / ((n : ℝ) + m) ^ 2 ≤ g n := by
    dsimp [g]; split_ifs with hn0
    · subst hn0; simp [sq, div_mul_cancel_left₀ hm_pos.ne']
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      rw [show (m : ℝ) * (1 / ((n : ℝ) - 1 + m) - 1 / ((n : ℝ) + m)) =
          (m : ℝ) / (((n : ℝ) - 1 + m) * ((n : ℝ) + m)) by field_simp; ring]
      exact div_le_div_of_nonneg_left hm_pos.le (mul_pos (by linarith) (by linarith))
        (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hreal_sum : ∑ n ∈ Finset.range N, g n ≤ 2 := by
    cases N with
    | zero => norm_num
    | succ k =>
      rw [Finset.sum_range_succ',
        show g 0 = (m : ℝ)⁻¹ from ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        show (∑ i ∈ Finset.range k, g (i + 1)) = (m : ℝ) * (1 / (m : ℝ) - 1 / ((k : ℝ) + m)) by
          simp_rw [show ∀ i : ℕ, g (i + 1) = (m : ℝ) * (1 / ((i : ℝ) + m) -
              1 / (((i + 1 : ℕ) : ℝ) + m)) from fun i ↦ by
            simp only [g, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            push_cast; ring_nf, ← Finset.mul_sum]; congr 1
          simpa [Nat.cast_add, add_assoc] using
            Finset.sum_range_sub' (fun i : ℕ ↦ (1 : ℝ) / ((i : ℝ) + m)) k]
      have h1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
      have h2 : (m : ℝ) * (1 / (m : ℝ) - 1 / ((k : ℝ) + m)) ≤ 1 := by
        have hk_pos : (0 : ℝ) ≤ 1 / ((k : ℝ) + m) := by positivity
        calc _ ≤ (m : ℝ) * (1 / (m : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
          _ = 1 := mul_one_div_cancel hm_pos.ne'
      linarith
  refine (Finset.sum_le_sum fun n _ ↦ ENNReal.ofReal_le_ofReal (hbound n)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · exact (ENNReal.ofReal_le_ofReal hreal_sum).trans_eq (by norm_num)
  · intro n _; dsimp [g]; split_ifs with hn0
    · positivity
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      exact mul_nonneg hm_pos.le
        (sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith)))

private lemma shannonEntropy_map_quantizeReal_le_of_memLp_two (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) {m : ℕ} (hm : 0 < m) :
    shannonEntropy (ν.map (quantizeReal m)) ≤
      ENNReal.ofReal (Real.log m + ∫ x, (2 * x ^ 2 + 8) ∂ν + 4) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hint_poly : Integrable (fun x : ℝ ↦ 2 * x ^ 2 + 8) ν :=
    ((by simpa [Real.norm_eq_abs, sq_abs] using hν.integrable_sq :
      Integrable (fun x : ℝ ↦ x ^ 2) ν).const_mul 2).add (integrable_const 8)
  let q : ℤ → ℝ := fun k ↦ (m : ℝ) / ((|k| : ℝ) + m) ^ 2
  have hq_pos (k : ℤ) : 0 < q k := div_pos hm_pos (sq_pos_of_pos (by positivity))
  have hq_le1 (k : ℤ) : q k ≤ 1 := (div_le_one (by positivity)).mpr <|
    (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ (|k| : ℝ))).trans <|
      le_self_pow₀ (by linarith [show (1 : ℝ) ≤ m from by exact_mod_cast hm,
        show (0 : ℝ) ≤ (|k| : ℝ) by positivity]) (by norm_num)
  have hlog_bound (k : ℤ) (x : ℝ) (hx : x ∈ qCell m k) :
      -Real.log (q k) ≤ Real.log m + (2 * x ^ 2 + 8) := by
    have hden_pos : (0 : ℝ) < (|k| : ℝ) / m + 1 := by positivity
    have h2 : x - (k : ℝ) / m ≤ 1 := by
      have hm1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hm)
      have hlt : x < (k : ℝ) / m + (m : ℝ)⁻¹ := by simpa [qCell, add_div, one_div] using hx.2
      linarith
    have hkm_le : (|k| : ℝ) / m ≤ |x| + 1 := by
      rw [show (|k| : ℝ) / m = |(k : ℝ) / m| from by rw [abs_div, abs_of_pos hm_pos]]
      calc |(k : ℝ) / m| = |((k : ℝ) / m - x) + x| := by ring_nf
        _ ≤ |(k : ℝ) / m - x| + |x| := abs_add_le _ _
        _ ≤ 1 + |x| := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith
        _ = |x| + 1 := add_comm _ _
    calc -Real.log (q k) = Real.log m + Real.log (((|k| : ℝ) / m + 1) ^ 2) := by
            dsimp [q]; rw [Real.log_div hm_pos.ne' (by positivity), neg_sub,
              show ((|k| : ℝ) + m) ^ 2 = (m : ℝ) ^ 2 * ((|k| : ℝ) / m + 1) ^ 2 by field_simp,
              Real.log_mul (sq_pos_of_pos hm_pos).ne' (sq_pos_of_pos hden_pos).ne',
              Real.log_pow, Nat.cast_ofNat]; ring
      _ ≤ Real.log m + ((|k| : ℝ) / m + 1) ^ 2 := by
            gcongr; exact (Real.log_le_sub_one_of_pos (sq_pos_of_pos hden_pos)).trans
              (sub_le_self _ zero_le_one)
      _ ≤ Real.log m + (|x| + 2) ^ 2 := by
            have hle : (|k| : ℝ) / m + 1 ≤ |x| + 2 := by linarith
            gcongr
      _ ≤ Real.log m + (2 * x ^ 2 + 8) := by rw [← sq_abs x]; nlinarith [sq_nonneg (|x| - 2)]
  have hterm (k : ℤ) : ENNReal.ofReal (Real.negMulLog (ν.real (qCell m k))) ≤
      ν (qCell m k) * ENNReal.ofReal (Real.log m) +
        (∫⁻ x in qCell m k, ENNReal.ofReal (2 * x ^ 2 + 8) ∂ν) + ENNReal.ofReal (q k) := by
    have hpt := negMulLog_le_mul_neg_log_add (measureReal_nonneg (μ := ν) (s := qCell m k))
      (hq_pos k)
    have hint_cell : ν (qCell m k) * ENNReal.ofReal (-Real.log (q k)) ≤
        ν (qCell m k) * ENNReal.ofReal (Real.log m) +
          ∫⁻ x in qCell m k, ENNReal.ofReal (2 * x ^ 2 + 8) ∂ν := by
      rw [← mul_comm (ENNReal.ofReal (-Real.log (q k))), ← setLIntegral_const,
        ← mul_comm (ENNReal.ofReal (Real.log m)), ← setLIntegral_const,
        ← lintegral_add_left (by fun_prop)]
      refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx ↦ ?_)
      rw [← ENNReal.ofReal_add (Real.log_nonneg (by exact_mod_cast hm)) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hlog_bound k x hx)
    refine (ENNReal.ofReal_le_ofReal (show Real.negMulLog (ν.real (qCell m k)) ≤
      ν.real (qCell m k) * (-Real.log (q k)) + q k by
        linarith [measureReal_nonneg (μ := ν) (s := qCell m k)])).trans ?_
    rw [ENNReal.ofReal_add (mul_nonneg measureReal_nonneg (neg_nonneg.mpr
      (Real.log_nonpos (hq_pos k).le (hq_le1 k)))) (hq_pos k).le,
      ENNReal.ofReal_mul measureReal_nonneg, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top ν _)]; gcongr
  have hsum_q : ∑' k : ℤ, ENNReal.ofReal (q k) ≤ 4 := by
    rw [← Equiv.tsum_eq Equiv.intEquivNatSumNat.symm (fun k ↦ ENNReal.ofReal (q k)),
      Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
    have hneg : ∑' n : ℕ, ENNReal.ofReal (q (Equiv.intEquivNatSumNat.symm (Sum.inr n))) ≤ 2 := by
      refine (tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_).trans
        (tsum_nat_shift_inv_sq_le m hm)
      dsimp [q, Equiv.intEquivNatSumNat]
      rw [show (|(Int.negSucc n)| : ℝ) = (n : ℝ) + 1 by
        rw [Int.negSucc_eq]; push_cast; rw [abs_of_neg (by linarith)]; ring]
      exact div_le_div_of_nonneg_left hm_pos.le (by positivity)
        (sq_le_sq' (by linarith) (by linarith))
    exact (add_le_add (by simpa [q, Equiv.intEquivNatSumNat] using tsum_nat_shift_inv_sq_le m hm)
      hneg).trans (by norm_num)
  rw [shannonEntropy_map_quantizeReal_eq_tsum_int ν hm]
  refine (tsum_le_tsum hterm).trans ?_
  simp_rw [tsum_add, ENNReal.tsum_mul_right,
    show ∑' k : ℤ, ν (qCell m k) = 1 by
      rw [← measure_iUnion (cell_partition_pairwiseDisjoint hm) fun _ ↦ measurableSet_Ico,
        cell_partition_iUnion hm, measure_univ], one_mul,
    show (∑' k : ℤ, ∫⁻ x in qCell m k, ENNReal.ofReal (2 * x ^ 2 + 8) ∂ν) =
        ENNReal.ofReal (∫ x, (2 * x ^ 2 + 8) ∂ν) by
      rw [← lintegral_iUnion (fun _ ↦ measurableSet_Ico) (cell_partition_pairwiseDisjoint hm),
        cell_partition_iUnion hm, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal hint_poly (ae_of_all _ fun _ ↦ by positivity)]]
  have hint_nn : 0 ≤ ∫ x, (2 * x ^ 2 + 8) ∂ν := integral_nonneg fun _ ↦ by positivity
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc _ ≤ ENNReal.ofReal (Real.log m) + ENNReal.ofReal (∫ x, (2 * x ^ 2 + 8) ∂ν) +
          ENNReal.ofReal 4 := by gcongr; simpa using hsum_q
    _ = ENNReal.ofReal (Real.log m + ∫ x, (2 * x ^ 2 + 8) ∂ν + 4) := by
        rw [← ENNReal.ofReal_add (Real.log_nonneg hm1) hint_nn,
          ← ENNReal.ofReal_add (add_nonneg (Real.log_nonneg hm1) hint_nn) (by norm_num)]

/-- For any probability measure `ν` on `ℝ` with `MemLp id 2 ν`, its uniform quantization at
any resolution `m : ℕ` has finite discrete Shannon entropy. -/
theorem shannonEntropy_map_quantizeReal_ne_top_of_memLp_two (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (m : ℕ) :
    shannonEntropy (ν.map (quantizeReal m)) ≠ ⊤ := by
  by_cases hm : m = 0
  · subst hm; rw [show quantizeReal 0 = fun _ ↦ 0 from funext quantizeReal_zero, Measure.map_const,
      measure_univ, one_smul, shannonEntropy_dirac]; exact ENNReal.zero_ne_top
  · exact ((shannonEntropy_map_quantizeReal_le_of_memLp_two ν hν
      (Nat.pos_of_ne_zero hm)).trans_lt ENNReal.ofReal_lt_top).ne

/-- **1D Gaussian Rényi information dimension**: for `0 < v`, `gaussianReal μ v` has Rényi
information dimension `1`. -/
theorem hasRenyiInfoDimReal_gaussianReal_pos (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    HasRenyiInfoDimReal (gaussianReal μ v) 1 := by
  let ν := gaussianReal μ v; have hmem : MemLp id 2 ν := IsGaussian.memLp_two_id
  let C : ℝ := ∫ x, (2 * x ^ 2 + 8) ∂ν + 4
  have hC_nn : 0 ≤ C := add_nonneg (integral_nonneg fun _ ↦ by positivity) (by norm_num)
  let M : ℝ := (Real.sqrt (2 * π * (v : ℝ)))⁻¹
  have hM_pos : 0 < M := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hcell_le {m : ℕ} (hm : 0 < m) (k : ℤ) : ν.real (qCell m k) ≤ M / m := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [Measure.real, gaussianReal_apply_eq_integral μ hv.ne' (qCell m k),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ico fun _ _ ↦
        gaussianPDFReal_nonneg μ v _)]
    have hvol : volume.real (qCell m k) = (m : ℝ)⁻¹ := by
      rw [qCell, Real.volume_real_Ico, max_eq_left]
      · rw [← sub_div]; ring_nf
      · rw [sub_nonneg]; apply div_le_div_of_nonneg_right _ hm_pos.le; linarith
    calc ∫ x in qCell m k, gaussianPDFReal μ v x
        ≤ ∫ _ in qCell m k, M := setIntegral_mono_on (integrable_gaussianPDFReal μ v).integrableOn
            (integrableOn_const (by rw [qCell, Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ico fun x _ ↦ by
              rw [gaussianPDFReal]; exact mul_le_of_le_one_right hM_pos.le
                (Real.exp_le_one_iff.mpr (by rw [neg_div, neg_nonpos]; positivity))
      _ = M / m := by rw [setIntegral_const, smul_eq_mul, mul_comm, hvol, div_eq_mul_inv]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt M
  have hlo : ∀ᶠ m : ℕ in Filter.atTop, ENNReal.ofReal (Real.log m) ≤
      shannonEntropy (ν.map (quantizeReal m)) + ENNReal.ofReal (max 0 (Real.log M)) := by
    filter_upwards [Filter.eventually_ge_atTop (max 2 N₀)] with m hm_ge
    have hm_pos : 0 < m := lt_of_lt_of_le (by omega) ((le_max_left 2 N₀).trans hm_ge)
    have hdiff_nn : 0 ≤ Real.log m - Real.log M := sub_nonneg.mpr <|
      Real.log_le_log hM_pos (hN₀.trans_le (Nat.cast_le.mpr ((le_max_right 2 N₀).trans hm_ge))).le
    have hterm_ge (k : ℤ) : ν (qCell m k) * ENNReal.ofReal (Real.log m - Real.log M) ≤
        ENNReal.ofReal (Real.negMulLog (ν.real (qCell m k))) := by
      by_cases hp0 : ν.real (qCell m k) = 0
      · simp [(ENNReal.toReal_eq_zero_iff _).mp hp0 |>.resolve_right (measure_ne_top ν _)]
      · have hp_pos : 0 < ν.real (qCell m k) := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp0)
        have hlogp : Real.log (ν.real (qCell m k)) ≤ Real.log M - Real.log m := by
          rw [← Real.log_div hM_pos.ne' (Nat.cast_pos.mpr hm_pos).ne']
          exact Real.log_le_log hp_pos (hcell_le hm_pos k)
        have hineq : ν.real (qCell m k) * (Real.log m - Real.log M) ≤
            Real.negMulLog (ν.real (qCell m k)) := by rw [Real.negMulLog]; nlinarith
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν (qCell m k)), ← Measure.real,
          ← ENNReal.ofReal_mul measureReal_nonneg]; exact ENNReal.ofReal_le_ofReal hineq
    have hsum_ge : ENNReal.ofReal (Real.log m - Real.log M) ≤
        shannonEntropy (ν.map (quantizeReal m)) := by
      rw [shannonEntropy_map_quantizeReal_eq_tsum_int ν hm_pos,
        ← one_mul (ENNReal.ofReal (Real.log m - Real.log M)), ← show (∑' k : ℤ, ν (qCell m k)) = 1
          by rw [← measure_iUnion (cell_partition_pairwiseDisjoint hm_pos)
            fun _ ↦ measurableSet_Ico, cell_partition_iUnion hm_pos, measure_univ],
        ← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hterm_ge
    calc ENNReal.ofReal (Real.log m)
        ≤ ENNReal.ofReal ((Real.log m - Real.log M) + max 0 (Real.log M)) :=
          ENNReal.ofReal_le_ofReal (by linarith [le_max_right 0 (Real.log M)])
      _ = ENNReal.ofReal (Real.log m - Real.log M) + ENNReal.ofReal (max 0 (Real.log M)) :=
          ENNReal.ofReal_add hdiff_nn (le_max_left 0 (Real.log M))
      _ ≤ _ := by gcongr
  have hhi : ∀ᶠ m : ℕ in Filter.atTop,
      shannonEntropy (ν.map (quantizeReal m)) ≤ ENNReal.ofReal (Real.log m) + ENNReal.ofReal C := by
    filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
    refine (shannonEntropy_map_quantizeReal_le_of_memLp_two ν hmem (by omega)).trans ?_
    rw [show Real.log m + ∫ x, (2 * x ^ 2 + 8) ∂ν + 4 = Real.log m + C from by dsimp [C]; ring,
      ENNReal.ofReal_add (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))) hC_nn]
  refine tendsto_div_log_squeeze hC_nn (le_max_left 0 (Real.log M))
    (shannonEntropy_map_quantizeReal_ne_top_of_memLp_two ν hmem) (fun _ ↦ ENNReal.ofReal_ne_top)
    hlo hhi (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm2
  have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm2)
  rw [ENNReal.toReal_ofReal hlog_pos.le, div_self hlog_pos.ne']

/-! #### Product additivity and linear/affine quantization bounds -/

private lemma shannonEntropy_map_toLp_pi_quantize {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (m : ℕ) :
    shannonEntropy (((Measure.pi μ).map (WithLp.toLp 2)).map (quantize m)) =
      ∑ i : ι, shannonEntropy ((μ i).map (quantizeReal m)) := by
  have hcomp : quantize m ∘ WithLp.toLp 2 =
      WithLp.toLp 2 ∘ (fun (x : ι → ℝ) i ↦ quantizeReal m (x i)) := by funext x; ext i; simp
  have hpi_meas : Measurable (fun (x : ι → ℝ) i ↦ quantizeReal m (x i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_quantizeReal m).comp (measurable_pi_apply i)
  rw [Measure.map_map (measurable_quantize m) (WithLp.measurable_toLp 2 (ι → ℝ)), hcomp,
    ← Measure.map_map (WithLp.measurable_toLp 2 (ι → ℝ)) hpi_meas,
    Measure.pi_map_pi fun i ↦ (measurable_quantizeReal m).aemeasurable]
  change shannonEntropy ((Measure.pi fun i ↦ (μ i).map (quantizeReal m)).map
    (MeasurableEquiv.toLp 2 (ι → ℝ))) = _
  rw [shannonEntropy_map_equiv]
  exact shannonEntropy_pi_of_isDiscreteLaw fun i ↦ isDiscreteLaw_map_quantizeReal (μ i) m

private lemma tendsto_finset_sum' {α ι : Type*} {f : ι → α → ℝ} {l : Filter α} {b : ι → ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (b i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **Product additivity of Rényi information dimension** for independent real coordinates
(guarded by eventual finiteness of each coordinate's quantized entropy). -/
theorem hasRenyiInfoDim_map_toLp_pi {ι : Type*} [Fintype ι]
    {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)] {d : ι → ℝ}
    (hfin : ∀ i, ∀ᶠ m in Filter.atTop, shannonEntropy ((μ i).map (quantizeReal m)) ≠ ⊤)
    (hdim : ∀ i, HasRenyiInfoDimReal (μ i) (d i)) :
    HasRenyiInfoDim ((Measure.pi μ).map (WithLp.toLp 2)) (∑ i : ι, d i) := by
  have hfin_all : ∀ᶠ m in Filter.atTop,
      ∀ i ∈ (Finset.univ : Finset ι), shannonEntropy ((μ i).map (quantizeReal m)) ≠ ⊤ :=
    (Filter.eventually_all.mpr hfin).mono fun _ h i _ ↦ h i
  have hcongr : (fun m : ℕ ↦ (shannonEntropy (((Measure.pi μ).map (WithLp.toLp 2)).map
        (quantize m))).toReal / Real.log m) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ ∑ i : ι, (shannonEntropy ((μ i).map (quantizeReal m))).toReal / Real.log m) := by
    filter_upwards [hfin_all] with m hm
    rw [shannonEntropy_map_toLp_pi_quantize μ m, ENNReal.toReal_sum hm, Finset.sum_div]
  exact Filter.Tendsto.congr' hcongr.symm (tendsto_finset_sum' Finset.univ fun i _ ↦ hdim i)

/-- Standard multivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ ι` has
Rényi information dimension equal to `Fintype.card ι`. -/
theorem hasRenyiInfoDim_multivariateGaussian_zero_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    HasRenyiInfoDim (multivariateGaussian (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ))
      (Fintype.card ι : ℝ) := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]
  simpa using hasRenyiInfoDim_map_toLp_pi (fun _ : ι ↦ Filter.Eventually.of_forall
    (shannonEntropy_map_quantizeReal_ne_top_of_memLp_two (gaussianReal 0 1)
      IsGaussian.memLp_two_id)) (fun _ : ι ↦ hasRenyiInfoDimReal_gaussianReal_pos 0 one_pos)

private lemma affine_quantize_fiber_encard {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) {m : ℕ} (hm : 0 < m) (y : EuclideanSpace ℝ ι) :
    {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ |
      (∃ x : EuclideanSpace ℝ ι, quantize m x = z.1 ∧
        quantize m (A.toEuclideanLin x + c) = z.2) ∧ z.1 = y}.encard ≤
      ((∏ i : κ, (Nat.ceil (∑ j : ι, |A i j|) + 2) : ℕ) : ℕ∞) := by
  have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun x ↦ A.toEuclideanLin x + c
  let N : κ → ℕ := fun i ↦ Nat.ceil (∑ j : ι, |A i j|) + 2
  let sNeg : κ → ℝ := fun i ↦ ∑ j : ι, max (-A i j) 0
  let sPos : κ → ℝ := fun i ↦ ∑ j : ι, max (A i j) 0
  have hsSum (i : κ) : sNeg i + sPos i = ∑ j : ι, |A i j| := by
    dsimp [sNeg, sPos]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rcases le_total (A i j) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), max_eq_right h, abs_of_nonpos h]; ring
    · rw [max_eq_right (by linarith : -A i j ≤ 0), max_eq_left h, abs_of_nonneg h]; ring
  let base : κ → ℤ := fun i ↦ ⌊(m : ℝ) * f y i - sNeg i⌋
  let ψ : (∀ i : κ, Fin (N i)) → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ := fun g ↦
    (y, WithLp.toLp 2 (fun i ↦ ((base i + (g i : ℤ) : ℤ) : ℝ) / m))
  have hsub : {z : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ |
      (∃ x : EuclideanSpace ℝ ι, quantize m x = z.1 ∧ quantize m (f x) = z.2) ∧ z.1 = y} ⊆
      Set.range ψ := by
    rintro ⟨z1, z2⟩ ⟨⟨x, hqx, hqfx⟩, hz1⟩; dsimp only at hqx hqfx hz1; subst hz1
    have hcoord (i : κ) : ∃ g : Fin (N i), ⌊(m : ℝ) * f x i⌋ = base i + (g : ℤ) := by
      have hdiff_eq : (m : ℝ) * f x i - (m : ℝ) * f z1 i =
          ∑ j : ι, A i j * ((m : ℝ) * (x j - quantize m x j)) := by
        have hlin : f x i - f z1 i = ∑ j : ι, A i j * (x j - z1 j) := by
          simp only [f, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
            add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [← mul_sub, hlin, ← hqx, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hbounds (j : ι) : -max (-A i j) 0 ≤ A i j * ((m : ℝ) * (x j - quantize m x j)) ∧
          A i j * ((m : ℝ) * (x j - quantize m x j)) ≤ max (A i j) 0 := by
        obtain ⟨h1, h2⟩ := quantizeReal_le_and_lt hm (x j)
        rw [← quantize_apply_eq_quantizeReal] at h1 h2
        have ht0 := mul_nonneg hm_rpos.le (sub_nonneg.mpr h1)
        have ht1 : (m : ℝ) * (x j - quantize m x j) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (by linarith) hm_rpos.le).trans_eq
            (mul_inv_cancel₀ hm_rpos.ne')
        rcases le_total (A i j) 0 with hA | hA
        · rw [max_eq_left (neg_nonneg.mpr hA), neg_neg, max_eq_right hA]
          exact ⟨by simpa using mul_le_mul_of_nonpos_left ht1 hA,
            mul_nonpos_of_nonpos_of_nonneg hA ht0⟩
        · rw [max_eq_right (neg_nonpos.mpr hA), neg_zero, max_eq_left hA]
          exact ⟨mul_nonneg hA ht0, by simpa using mul_le_mul_of_nonneg_left ht1 hA⟩
      have hlo : (m : ℝ) * f z1 i - sNeg i ≤ (m : ℝ) * f x i := by
        have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hbounds j).1
        rw [Finset.sum_neg_distrib] at hs; linarith
      have hhi : (m : ℝ) * f x i ≤ (m : ℝ) * f z1 i + sPos i := by
        have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ (hbounds j).2; linarith
      have hbase_le : base i ≤ ⌊(m : ℝ) * f x i⌋ := Int.floor_mono hlo
      have hdiff_lt : (⌊(m : ℝ) * f x i⌋ : ℝ) - base i < N i := by
        dsimp [N]; push_cast
        linarith [Int.floor_le ((m : ℝ) * f x i),
          Int.lt_floor_add_one ((m : ℝ) * f z1 i - sNeg i), Nat.le_ceil (∑ j : ι, |A i j|), hsSum i]
      have hnat_lt : (⌊(m : ℝ) * f x i⌋ - base i).toNat < N i := by
        have hlt_int : ⌊(m : ℝ) * f x i⌋ - base i < (N i : ℤ) := by
          exact_mod_cast (by simpa using hdiff_lt : ((⌊(m : ℝ) * f x i⌋ - base i : ℤ) : ℝ) < N i)
        omega
      refine ⟨⟨(⌊(m : ℝ) * f x i⌋ - base i).toNat, hnat_lt⟩, ?_⟩
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hbase_le)]; ring
    choose g hg using hcoord; refine ⟨g, Prod.ext rfl ?_⟩
    ext i; rw [← hqfx, quantize_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne', hg i]
  classical
  refine (Set.encard_mono hsub).trans ?_; rw [← Set.image_univ]
  exact (Set.encard_image_le ψ Set.univ).trans_eq
    (by rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_pi]; simp [N])

/-- **Affine-image quantization fiber bound**: pushing any probability measure `μ` on
`EuclideanSpace ℝ ι` through `x ↦ A x + c` increases the quantized Shannon entropy by at most
`log (∏ i, (⌈∑ j, |A i j|⌉ + 2))`. -/
theorem shannonEntropy_map_affine_quantize_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (μ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure μ]
    (A : Matrix κ ι ℝ) (c : EuclideanSpace ℝ κ) (m : ℕ) :
    shannonEntropy ((μ.map (fun x ↦ A.toEuclideanLin x + c)).map (quantize m)) ≤
      shannonEntropy (μ.map (quantize m)) +
        ENNReal.ofReal (Real.log ((∏ i : κ, (Nat.ceil (∑ j : ι, |A i j|) + 2) : ℕ) : ℝ)) := by
  by_cases hm : m = 0
  · subst hm; rw [show (μ.map (fun x ↦ A.toEuclideanLin x + c)).map (quantize 0) = Measure.dirac 0
      by rw [show (quantize 0 : EuclideanSpace ℝ κ → EuclideanSpace ℝ κ) = fun _ ↦ 0 from
        funext quantize_zero, Measure.map_const, measure_univ, one_smul],
      shannonEntropy_dirac]; exact zero_le
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ := fun x ↦ A.toEuclideanLin x + c
  have hf_meas : Measurable f :=
    (A.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const).measurable
  let Z : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι × EuclideanSpace ℝ κ :=
    fun x ↦ (quantize m x, quantize m (f x))
  have hZ_meas : Measurable Z :=
    (measurable_quantize m).prodMk ((measurable_quantize m).comp hf_meas)
  have hZ_disc : IsDiscreteLaw (μ.map Z) := isDiscreteLaw_of_countable_range hZ_meas.aemeasurable
    (((countable_range_quantize m).prod (countable_range_quantize m)).mono
      (by rintro _ ⟨x, rfl⟩; exact ⟨⟨x, rfl⟩, ⟨f x, rfl⟩⟩))
  have hle1 : shannonEntropy ((μ.map f).map (quantize m)) ≤ shannonEntropy (μ.map Z) := by
    rw [show (μ.map f).map (quantize m) = (μ.map Z).map Prod.snd by
      rw [Measure.map_map measurable_snd hZ_meas, Measure.map_map (measurable_quantize m) hf_meas]
      rfl]
    exact shannonEntropy_map_le_of_isDiscreteLaw hZ_disc measurable_snd.aemeasurable
  have hle2 : shannonEntropy (μ.map Z) ≤ shannonEntropy ((μ.map Z).map Prod.fst) +
      ENNReal.ofReal (Real.log ((∏ i : κ, (Nat.ceil (∑ j : ι, |A i j|) + 2) : ℕ) : ℝ)) := by
    refine shannonEntropy_le_map_add_log_card hZ_disc measurable_fst.aemeasurable _ fun y ↦ ?_
    refine (Set.encard_mono ?_).trans (affine_quantize_fiber_encard A c hm_pos y)
    rintro ⟨z1, z2⟩ ⟨hz, hz1⟩; refine ⟨?_, hz1⟩
    by_contra hnot; apply hz
    have hpre : Z ⁻¹' {(z1, z2)} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hnot ⟨x, congrArg Prod.fst hx, congrArg Prod.snd hx⟩
    rw [Measure.map_apply hZ_meas (measurableSet_singleton _), hpre, measure_empty]
  rw [← show (μ.map Z).map Prod.fst = μ.map (quantize m) by
    rw [Measure.map_map measurable_fst hZ_meas]; rfl]
  exact hle1.trans hle2

/-- **Linear-image quantization bound** for a standard Gaussian random vector `U`. -/
theorem shannonEntropy_map_linear_quantize_le {Ω ι κ : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → EuclideanSpace ℝ ι} (hU : HasLaw U (multivariateGaussian 0 1) P)
    (A : Matrix κ ι ℝ) (m : ℕ) :
    shannonEntropy ((P.map (A.toEuclideanLin ∘ U)).map (quantize m)) ≤
      shannonEntropy ((P.map U).map (quantize m)) +
        ENNReal.ofReal (Real.log ((∏ i : κ, (Nat.ceil (∑ j : ι, |A i j|) + 2) : ℕ) : ℝ)) := by
  have hAm : Measurable (A.toEuclideanLin : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) :=
    A.toEuclideanLin.continuous_of_finiteDimensional.measurable
  rw [← AEMeasurable.map_map_of_aemeasurable hAm.aemeasurable hU.aemeasurable]
  simpa using shannonEntropy_map_affine_quantize_le (P.map U) A 0 m

private lemma rank_orthogonal_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix.orthogonalGroup ι ℝ) {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((Q : Matrix ι ι ℝ) * Matrix.diagonal d * (Q : Matrix ι ι ℝ)ᵀ).rank =
      Fintype.card {i : ι // 0 < d i} := by
  have hQ_det : IsUnit (Q : Matrix ι ι ℝ).det := by
    have hdet := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp Q.property)
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_of_mul_isUnit_left (hdet.symm ▸ isUnit_one)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rwa [Matrix.det_transpose]),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hQ_det, Matrix.rank_diagonal]
  exact Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, lt_of_le_of_ne (hd i) hi.symm⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, hi.ne'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Rényi Dimension Theorem for Multivariate Gaussians**: for any mean `m : EuclideanSpace ℝ ι`
and any positive-semidefinite covariance matrix `S : Matrix ι ι ℝ`, the Rényi information
dimension of `multivariateGaussian m S` equals `S.rank`. -/
theorem hasRenyiInfoDim_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    HasRenyiInfoDim (multivariateGaussian m₀ S) (S.rank : ℝ) := by
  obtain ⟨Q, d, hd, hS_eq⟩ := hS.exists_orthogonal_mul_diagonal_mul_transpose
  let R := {i : ι // 0 < d i}
  have hrank : S.rank = Fintype.card R := by rw [hS_eq]; exact rank_orthogonal_diagonal Q hd
  let B : Matrix ι R ℝ := Matrix.of fun k (j : R) ↦ (Q : Matrix ι ι ℝ) k j.1 * Real.sqrt (d j.1)
  let C : Matrix R ι ℝ := Matrix.of fun (j : R) k ↦ (Real.sqrt (d j.1))⁻¹ * (Q : Matrix ι ι ℝ) k j.1
  have hB_cov : B * (1 : Matrix R R ℝ) * Bᵀ = S := by
    rw [Matrix.mul_one, hS_eq]; ext k₁ k₂
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show (∑ x : R, ((Q : Matrix ι ι ℝ) k₁ x.1 * Real.sqrt (d x.1)) *
        ((Q : Matrix ι ι ℝ) k₂ x.1 * Real.sqrt (d x.1))) =
        ∑ x : R, (Q : Matrix ι ι ℝ) k₁ x.1 * d x.1 * (Q : Matrix ι ι ℝ) k₂ x.1 from
      Finset.sum_congr rfl fun x _ ↦ by
        rw [show (Q : Matrix ι ι ℝ) k₁ x.1 * Real.sqrt (d x.1) * ((Q : Matrix ι ι ℝ) k₂ x.1 *
          Real.sqrt (d x.1)) = (Q : Matrix ι ι ℝ) k₁ x.1 * (Real.sqrt (d x.1) *
          Real.sqrt (d x.1)) * (Q : Matrix ι ι ℝ) k₂ x.1 by ring, Real.mul_self_sqrt (hd x.1)],
      show (∑ x : R, (Q : Matrix ι ι ℝ) k₁ x.1 * d x.1 * (Q : Matrix ι ι ℝ) k₂ x.1) =
        ∑ i : ι, if 0 < d i then (Q : Matrix ι ι ℝ) k₁ i * d i * (Q : Matrix ι ι ℝ) k₂ i else 0 by
          rw [← Finset.sum_filter, ← Finset.sum_coe_sort (Finset.univ.filter fun i ↦ 0 < d i)]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun i ↦ by simp) _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; split_ifs with hdi
    · rfl
    · simp [le_antisymm (not_lt.mp hdi) (hd i)]
  have hCQ (j : R) (l : ι) :
      (C * (Q : Matrix ι ι ℝ)) j l = if j.1 = l then (Real.sqrt (d j.1))⁻¹ else 0 := by
    have hQTQ := congrArg (fun M : Matrix ι ι ℝ ↦ M j.1 l)
      ((Matrix.mem_orthogonalGroup_iff' _ _).mp Q.property)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hQTQ
    simp only [C, Matrix.mul_apply, Matrix.of_apply, mul_assoc, ← Finset.mul_sum, hQTQ]
    split_ifs <;> simp
  have hC_cov : C * S * Cᵀ = (1 : Matrix R R ℝ) := by
    rw [hS_eq, show C * ((Q : Matrix ι ι ℝ) * Matrix.diagonal d * (Q : Matrix ι ι ℝ)ᵀ) * Cᵀ =
      (C * (Q : Matrix ι ι ℝ)) * Matrix.diagonal d * (C * (Q : Matrix ι ι ℝ))ᵀ by
        rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]]
    ext j₁ j₂; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, hCQ,
      mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
    by_cases hj : j₁ = j₂
    · subst hj; have hsq_pos : 0 < Real.sqrt (d j₁.1) := Real.sqrt_pos.mpr j₁.2
      simp only [↓reduceIte]
      calc (Real.sqrt (d j₁.1))⁻¹ * d j₁.1 * (Real.sqrt (d j₁.1))⁻¹
          = (Real.sqrt (d j₁.1))⁻¹ * (Real.sqrt (d j₁.1) * Real.sqrt (d j₁.1)) *
              (Real.sqrt (d j₁.1))⁻¹ := by congr 2; exact (Real.mul_self_sqrt j₁.2.le).symm
        _ = 1 := by
            rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul, mul_inv_cancel₀ hsq_pos.ne']
    · have hj' : j₁.1 ≠ j₂.1 := fun h ↦ hj (Subtype.ext h); simp [hj, hj']
  let γR : Measure (EuclideanSpace ℝ R) :=
    multivariateGaussian (0 : EuclideanSpace ℝ R) (1 : Matrix R R ℝ)
  let ν : Measure (EuclideanSpace ℝ ι) := multivariateGaussian m₀ S
  have hγ_fin (m : ℕ) : shannonEntropy (γR.map (quantize m)) ≠ ⊤ := by
    rw [show γR = (Measure.pi fun _ : R ↦ gaussianReal 0 1).map (WithLp.toLp 2) from
        TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0,
      shannonEntropy_map_toLp_pi_quantize, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (shannonEntropy_map_quantizeReal_ne_top_of_memLp_two (gaussianReal 0 1)
        IsGaussian.memLp_two_id m)
  have hupper (m : ℕ) : shannonEntropy (ν.map (quantize m)) ≤ shannonEntropy (γR.map (quantize m)) +
      ENNReal.ofReal (Real.log ((∏ i : ι, (Nat.ceil (∑ j : R, |B i j|) + 2) : ℕ) : ℝ)) := by
    rw [show ν = γR.map (fun u ↦ B.toEuclideanLin u + m₀) by
      have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : EuclideanSpace ℝ R)
        Matrix.PosSemidef.one B m₀; rw [map_zero, zero_add, hB_cov] at h; exact h.symm]
    exact shannonEntropy_map_affine_quantize_le γR B m₀ m
  have hlower (m : ℕ) : shannonEntropy (γR.map (quantize m)) ≤ shannonEntropy (ν.map (quantize m)) +
      ENNReal.ofReal (Real.log ((∏ i : R, (Nat.ceil (∑ j : ι, |C i j|) + 2) : ℕ) : ℝ)) := by
    rw [show γR = ν.map (fun x ↦ C.toEuclideanLin x + (-C.toEuclideanLin m₀)) by
      have h := TauCeti.Probability.map_affine_multivariateGaussian m₀ hS C (-C.toEuclideanLin m₀)
      rw [add_neg_cancel, hC_cov] at h; exact h.symm]
    exact shannonEntropy_map_affine_quantize_le ν C (-C.toEuclideanLin m₀) m
  rw [hasRenyiInfoDim_iff, hrank]
  exact tendsto_div_log_squeeze
    (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.one_le_prod fun _ _ ↦ by omega)))
    (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.one_le_prod fun _ _ ↦ by omega)))
    (fun m ↦ ((hupper m).trans_lt (ENNReal.add_lt_top.mpr
      ⟨(hγ_fin m).lt_top, ENNReal.ofReal_lt_top⟩)).ne)
    hγ_fin (.of_forall hlower) (.of_forall hupper) hasRenyiInfoDim_multivariateGaussian_zero_one

/-! #### Concrete `[Nontrivial]` positive and negative witnesses -/

/-- Negative discrete-law witness: a continuous Gaussian `gaussianReal μ v` (`0 < v`) is NOT a
discrete probability law, even though its totalized `shannonEntropy` evaluates to `0`. -/
theorem not_isDiscreteLaw_gaussianReal_pos (μ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    ¬ IsDiscreteLaw (gaussianReal μ v) := by
  have _ : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv.ne'
  rw [isDiscreteLaw_iff]
  have h0 : ∀ x : ℝ, (gaussianReal μ v) {x} = 0 := fun x ↦ measure_singleton x; simp [h0]

/-- Standard 1D Gaussian `gaussianReal 0 1` has Rényi information dimension `1` (and not `0`). -/
theorem hasRenyiInfoDimReal_gaussianReal_zero_one :
    HasRenyiInfoDimReal (gaussianReal 0 1) 1 ∧ ¬ HasRenyiInfoDimReal (gaussianReal 0 1) 0 := by
  have h1 := hasRenyiInfoDimReal_gaussianReal_pos 0 (v := 1) one_pos
  exact ⟨h1, fun h0 ↦ one_ne_zero (h1.unique h0)⟩

/-- Point mass `Measure.dirac (0 : ℝ)` has Rényi information dimension `0` (and not `1`). -/
theorem hasRenyiInfoDimReal_dirac_zero : HasRenyiInfoDimReal (Measure.dirac (0 : ℝ)) 0 ∧
    ¬ HasRenyiInfoDimReal (Measure.dirac (0 : ℝ)) 1 := by
  have h0 := hasRenyiInfoDimReal_dirac (0 : ℝ); exact ⟨h0, fun h1 ↦ zero_ne_one (h0.unique h1)⟩

/-- Singular bivariate Gaussian `multivariateGaussian 0 (Matrix.diagonal ![1, 0])` on
`EuclideanSpace ℝ (Fin 2)` has Rényi information dimension `1`, strictly less than `2`. -/
theorem hasRenyiInfoDim_multivariateGaussian_diagonal_fin_two :
    HasRenyiInfoDim
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.diagonal ![1, 0])) 1 ∧
      ¬ HasRenyiInfoDim
          (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (Matrix.diagonal ![1, 0])) 2 := by
  have hpsd : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hrank : (Matrix.diagonal (![1, 0] : Fin 2 → ℝ)).rank = 1 := by
    rw [Matrix.rank_diagonal]
    have hcard : Fintype.card {i : Fin 2 // (![1, 0] : Fin 2 → ℝ) i ≠ 0} =
        Fintype.card {i : Fin 2 // i = 0} := Fintype.card_congr
      { toFun := fun ⟨i, hi⟩ ↦ ⟨i, by fin_cases i <;> simp_all⟩
        invFun := fun ⟨i, hi⟩ ↦ ⟨i, by subst hi; norm_num⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hcard, Fintype.card_unique]
  have h1 := hasRenyiInfoDim_multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) hpsd
  rw [hrank, Nat.cast_one] at h1; exact ⟨h1, fun h2 ↦ by linarith [h1.unique h2]⟩

/-- Standard bivariate Gaussian `multivariateGaussian 0 1` on `EuclideanSpace ℝ (Fin 2)` has
full Rényi information dimension `2`. -/
theorem hasRenyiInfoDim_multivariateGaussian_one_fin_two : HasRenyiInfoDim
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ)) 2 := by
  simpa using hasRenyiInfoDim_multivariateGaussian_zero_one (ι := Fin 2)
end RenyiDimension
end PaperLib.InformationTheory
end
