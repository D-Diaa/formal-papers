module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfiniteAdeleRing
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Units
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.SUnits.Lattice
import TauCeti.NumberTheory.NumberField.SUnits.LogEmbedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The `S`-Adele Ring, `S`-Ideles, Norm Splitting, and Compact Fundamental Sets

For a number field `K` and a finite set `S` of finite places (`HeightOneSpectrum (𝓞 K)`), this
module develops the topological ring of `S`-adeles `𝔸_{K,S} = K_∞ × ∏_{v ∈ S} K_v` and its unit
group of `S`-ideles `𝕀_{K,S} = 𝔸_{K,S}ˣ` directly on top of Mathlib's `InfiniteAdeleRing K` and
`v.adicCompletion K` together with TauCeti's archimedean completions, `S`-unit lattice, and
nonarchimedean local-field compactness infrastructure.

## Main definitions

* `NumberField.AdelicTheta.FiniteSAdeles`: the finite `S`-adele product `∏_{v ∈ S} K_v`.
* `NumberField.AdelicTheta.SAdeles`: the `S`-adele ring `K_∞ × ∏_{v ∈ S} K_v`.
* `NumberField.AdelicTheta.sFiniteIntegers`: the compact open integral subring `∏_{v ∈ S} 𝒪_v`.
* `NumberField.AdelicTheta.sAdeleEmbedding`: the diagonal ring embedding `K →+* SAdeles K S`.
* `NumberField.AdelicTheta.SIdeles`: the `S`-idele group `(SAdeles K S)ˣ`.
* `NumberField.AdelicTheta.sIdeleUnitEmbedding`, `NumberField.AdelicTheta.sUnitToSIdele`: the
  diagonal embeddings of `Kˣ` and of the `S`-unit group `S.unit K` into `SIdeles K S`.
* `NumberField.AdelicTheta.sAdeleToMixed`: the homeomorphism
  `SAdeles K S ≃ₜ mixedEmbedding.mixedSpace K × FiniteSAdeles K S`.
* `NumberField.AdelicTheta.sIdeleNormAux`, `NumberField.AdelicTheta.sIdeleNorm`,
  `NumberField.AdelicTheta.sIdelesNormOne`: the continuous `S`-idelic norm homomorphism
  `SIdeles K S →* ℝ≥0ˣ` and its norm-one kernel subgroup.
* `NumberField.AdelicTheta.sIdeleNormSection`: the continuous homomorphic section
  `ℝ≥0ˣ →ₜ* SIdeles K S` placing `t ^ [K : ℚ]⁻¹` at every infinite place and `1` at every `v ∈ S`.
* `NumberField.AdelicTheta.natScaleFiniteSAdeles`, `NumberField.AdelicTheta.sIdeleOfPosNat`:
  scaling of `FiniteSAdeles K S` by a positive natural number `N` and the corresponding `S`-idele.

## Main results

* `NumberField.AdelicTheta.isCompact_sFiniteIntegers`,
  `NumberField.AdelicTheta.isOpen_sFiniteIntegers`,
  `NumberField.AdelicTheta.isClosed_sFiniteIntegers`: `∏_{v ∈ S} 𝒪_v` is compact and open.
* `NumberField.AdelicTheta.sIdeleNorm_sUnitToSIdele`: the `S`-unit product formula on `SIdeles K S`.
* `NumberField.AdelicTheta.sIdeleNorm_sIdeleNormSection`,
  `NumberField.AdelicTheta.sIdeleNorm_surjective`,
  `NumberField.AdelicTheta.sIdele_eq_section_mul_normOne`: the `S`-idelic norm splitting.
* `NumberField.AdelicTheta.exists_pos_bounds_of_isCompact_sIdeles`: uniform positive two-sided
  norm bounds on any compact subset of `SIdeles K S`.
* `NumberField.AdelicTheta.exists_compact_fundamentalSet_sIdelesNormOne`: existence of a compact
  fundamental set for the `S`-unit action on `sIdelesNormOne K S` with explicit two-sided place-norm
  bounds.
* `NumberField.AdelicTheta.exists_pos_nat_mul_mem_sFiniteIntegers_of_isCompact`: denominator
  clearing by a single positive natural number `N` on any compact subset of `FiniteSAdeles K S`.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal

namespace NumberField.AdelicTheta

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private lemma infiniteAdeleRing_one_apply (w : InfinitePlace K) :
    (1 : InfiniteAdeleRing K) w = 1 :=
  rfl

omit [NumberField K] in
private lemma infiniteAdeleRing_mul_apply (a b : InfiniteAdeleRing K) (w : InfinitePlace K) :
    (a * b) w = a w * b w :=
  rfl

/-! ### 1. The `S`-adele ring and its finite integral subring -/

section SAdeles

variable (K) in
/-- The finite part of the `S`-adele ring: the finite product `∏_{v ∈ S} K_v` of completions of
`K` at the places in `S`. -/
abbrev FiniteSAdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  ∀ v : S, v.1.adicCompletion K

variable (K) in
/-- The `S`-adele ring `𝔸_{K,S} = K_∞ × ∏_{v ∈ S} K_v` of a number field `K` relative to a finite
set `S` of finite places. -/
abbrev SAdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  InfiniteAdeleRing K × FiniteSAdeles K S

variable (K) in
/-- The finite integral subring `∏_{v ∈ S} 𝒪_v` as a subset of `FiniteSAdeles K S`. -/
def sFiniteIntegers (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (FiniteSAdeles K S) :=
  {x | ∀ v : S, x v ∈ v.1.adicCompletionIntegers K}

variable {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- Membership in `sFiniteIntegers K S` is integrality at every place in `S`. -/
@[simp]
theorem mem_sFiniteIntegers_iff {x : FiniteSAdeles K S} :
    x ∈ sFiniteIntegers K S ↔ ∀ v : S, x v ∈ v.1.adicCompletionIntegers K :=
  Iff.rfl

/-- An element of `FiniteSAdeles K S` is integral at every `v ∈ S` if and only if its local norm
is at most `1` at every `v ∈ S`. -/
theorem mem_sFiniteIntegers_iff_norm_le_one {x : FiniteSAdeles K S} :
    x ∈ sFiniteIntegers K S ↔ ∀ v : S, ‖x v‖ ≤ 1 := by
  simp only [mem_sFiniteIntegers_iff, HeightOneSpectrum.mem_adicCompletionIntegers,
    Valued.toNormedField.norm_le_one_iff]

/-- The integral subset `sFiniteIntegers K S = ∏_{v ∈ S} 𝒪_v` is compact in `FiniteSAdeles K S`. -/
theorem isCompact_sFiniteIntegers : IsCompact (sFiniteIntegers K S) := by
  have heq : sFiniteIntegers K S =
      Set.univ.pi fun v : S ↦ (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K)) := by
    ext x
    simp
  rw [heq]
  refine isCompact_univ_pi fun v ↦ ?_
  have : Finite (𝓞 K ⧸ v.1.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.1.ne_bot
  exact isCompact_iff_compactSpace.mpr
    (inferInstanceAs (CompactSpace (v.1.adicCompletionIntegers K)))

/-- The integral subset `sFiniteIntegers K S = ∏_{v ∈ S} 𝒪_v` is open in `FiniteSAdeles K S`. -/
theorem isOpen_sFiniteIntegers : IsOpen (sFiniteIntegers K S) := by
  have heq : sFiniteIntegers K S =
      Set.univ.pi fun v : S ↦ (v.1.adicCompletionIntegers K : Set (v.1.adicCompletion K)) := by
    ext x
    simp
  rw [heq]
  refine isOpen_set_pi Set.finite_univ fun v _ ↦ ?_
  exact Valued.isOpen_valuationSubring (v.1.adicCompletion K)

/-- The integral subset `sFiniteIntegers K S = ∏_{v ∈ S} 𝒪_v` is closed in `FiniteSAdeles K S`. -/
theorem isClosed_sFiniteIntegers : IsClosed (sFiniteIntegers K S) :=
  isCompact_sFiniteIntegers.isClosed

/-- Zero lies in `sFiniteIntegers K S`. -/
theorem zero_mem_sFiniteIntegers : (0 : FiniteSAdeles K S) ∈ sFiniteIntegers K S :=
  fun v ↦ (v.1.adicCompletionIntegers K).zero_mem

/-- One lies in `sFiniteIntegers K S`. -/
theorem one_mem_sFiniteIntegers : (1 : FiniteSAdeles K S) ∈ sFiniteIntegers K S :=
  fun v ↦ (v.1.adicCompletionIntegers K).one_mem

/-- `sFiniteIntegers K S` is closed under addition. -/
theorem add_mem_sFiniteIntegers {x y : FiniteSAdeles K S}
    (hx : x ∈ sFiniteIntegers K S) (hy : y ∈ sFiniteIntegers K S) :
    x + y ∈ sFiniteIntegers K S :=
  fun v ↦ add_mem (hx v) (hy v)

/-- `sFiniteIntegers K S` is closed under negation. -/
theorem neg_mem_sFiniteIntegers {x : FiniteSAdeles K S} (hx : x ∈ sFiniteIntegers K S) :
    -x ∈ sFiniteIntegers K S :=
  fun v ↦ neg_mem (hx v)

/-- `sFiniteIntegers K S` is closed under multiplication. -/
theorem mul_mem_sFiniteIntegers {x y : FiniteSAdeles K S}
    (hx : x ∈ sFiniteIntegers K S) (hy : y ∈ sFiniteIntegers K S) :
    x * y ∈ sFiniteIntegers K S :=
  fun v ↦ mul_mem (hx v) (hy v)

end SAdeles

/-! ### 2. Diagonal embeddings of `K`, `Kˣ`, and `S`-units, and mixed-space transport -/

section Embeddings

variable (K) in
/-- The diagonal ring embedding of `K` into the `S`-adele ring `SAdeles K S`. -/
def sAdeleEmbedding (S : Finset (HeightOneSpectrum (𝓞 K))) : K →+* SAdeles K S :=
  (algebraMap K (InfiniteAdeleRing K)).prod
    (RingHom.pi fun v : S ↦ algebraMap K (v.1.adicCompletion K))

/-- The infinite component of `sAdeleEmbedding K S x` is the diagonal infinite adele of `x`. -/
@[simp]
theorem sAdeleEmbedding_fst (S : Finset (HeightOneSpectrum (𝓞 K))) (x : K) :
    (sAdeleEmbedding K S x).1 = algebraMap K (InfiniteAdeleRing K) x := by
  rfl

/-- The finite component of `sAdeleEmbedding K S x` at `v ∈ S` is `algebraMap K K_v x`. -/
@[simp]
theorem sAdeleEmbedding_snd (S : Finset (HeightOneSpectrum (𝓞 K))) (x : K) (v : S) :
    (sAdeleEmbedding K S x).2 v = algebraMap K (v.1.adicCompletion K) x := by
  rfl

/-- The diagonal embedding `sAdeleEmbedding K S` is injective. -/
theorem sAdeleEmbedding_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sAdeleEmbedding K S) := by
  intro x y hxy
  exact (algebraMap K (InfiniteAdeleRing K)).injective (congrArg Prod.fst hxy)

variable (K) in
/-- The `S`-idele group `𝕀_{K,S} = (SAdeles K S)ˣ`, equipped with the unit-group topology. -/
abbrev SIdeles (S : Finset (HeightOneSpectrum (𝓞 K))) :=
  (SAdeles K S)ˣ

variable (K) in
/-- The diagonal embedding of `Kˣ` into the `S`-idele group `SIdeles K S`. -/
def sIdeleUnitEmbedding (S : Finset (HeightOneSpectrum (𝓞 K))) : Kˣ →* SIdeles K S :=
  Units.map (sAdeleEmbedding K S).toMonoidHom

/-- The infinite component of `sIdeleUnitEmbedding K S x` is `algebraMap K K_∞ x`. -/
@[simp]
theorem coe_sIdeleUnitEmbedding_fst (S : Finset (HeightOneSpectrum (𝓞 K))) (x : Kˣ) :
    ((sIdeleUnitEmbedding K S x : SAdeles K S)).1 = algebraMap K (InfiniteAdeleRing K) x := by
  rfl

/-- The finite component of `sIdeleUnitEmbedding K S x` at `v ∈ S` is `algebraMap K K_v x`. -/
@[simp]
theorem coe_sIdeleUnitEmbedding_snd (S : Finset (HeightOneSpectrum (𝓞 K))) (x : Kˣ) (v : S) :
    ((sIdeleUnitEmbedding K S x : SAdeles K S)).2 v = algebraMap K (v.1.adicCompletion K) x := by
  rfl

/-- The diagonal embedding `sIdeleUnitEmbedding K S : Kˣ →* SIdeles K S` is injective. -/
theorem sIdeleUnitEmbedding_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sIdeleUnitEmbedding K S) := by
  intro x y hxy
  exact Units.ext <| sAdeleEmbedding_injective S (congrArg Units.val hxy)

variable (K) in
/-- The diagonal embedding of the `S`-unit group `S.unit K` into `SIdeles K S`. -/
def sUnitToSIdele (S : Finset (HeightOneSpectrum (𝓞 K))) :
    (S : Set (HeightOneSpectrum (𝓞 K))).unit K →* SIdeles K S :=
  (sIdeleUnitEmbedding K S).comp (Subgroup.subtype _)

/-- The infinite component of `sUnitToSIdele K S ξ` is `algebraMap K K_∞ ξ`. -/
@[simp]
theorem coe_sUnitToSIdele_fst (S : Finset (HeightOneSpectrum (𝓞 K)))
    (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    ((sUnitToSIdele K S ξ : SAdeles K S)).1 = algebraMap K (InfiniteAdeleRing K) (ξ : Kˣ) := by
  rfl

/-- The finite component of `sUnitToSIdele K S ξ` at `v ∈ S` is `algebraMap K K_v ξ`. -/
@[simp]
theorem coe_sUnitToSIdele_snd (S : Finset (HeightOneSpectrum (𝓞 K)))
    (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (v : S) :
    ((sUnitToSIdele K S ξ : SAdeles K S)).2 v = algebraMap K (v.1.adicCompletion K) (ξ : Kˣ) := by
  rfl

/-- The diagonal embedding `sUnitToSIdele K S` of `S`-units into `SIdeles K S` is injective. -/
theorem sUnitToSIdele_injective (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Function.Injective (sUnitToSIdele K S) :=
  (sIdeleUnitEmbedding_injective S).comp Subtype.val_injective

variable (K) in
/-- The homeomorphism `SAdeles K S ≃ₜ mixedEmbedding.mixedSpace K × FiniteSAdeles K S`
transporting the archimedean factor to Minkowski mixed space and leaving the finite factor
unchanged. -/
def sAdeleToMixed (S : Finset (HeightOneSpectrum (𝓞 K))) :
    SAdeles K S ≃ₜ mixedEmbedding.mixedSpace K × FiniteSAdeles K S :=
  (InfiniteAdeleRing.homeomorphMixedSpace K).prodCongr (Homeomorph.refl _)

/-- Evaluation of `sAdeleToMixed K S` on a pair `(a, x)`. -/
@[simp]
theorem sAdeleToMixed_apply (S : Finset (HeightOneSpectrum (𝓞 K))) (z : SAdeles K S) :
    sAdeleToMixed K S z = (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1, z.2) :=
  Prod.ext (InfiniteAdeleRing.homeomorphMixedSpace_apply K z.1) rfl

/-- Evaluation of `(sAdeleToMixed K S).symm` on a pair `(y, x)`. -/
@[simp]
theorem sAdeleToMixed_symm_apply (S : Finset (HeightOneSpectrum (𝓞 K)))
    (z : mixedEmbedding.mixedSpace K × FiniteSAdeles K S) :
    (sAdeleToMixed K S).symm z = ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm z.1, z.2) :=
  Prod.ext (InfiniteAdeleRing.homeomorphMixedSpace_symm_apply K z.1) rfl

omit [NumberField K] in
/-- Transporting an infinite adele `a` to Minkowski mixed space via
`InfiniteAdeleRing.ringEquiv_mixedSpace K` preserves the local absolute value at every infinite
place `w`. -/
theorem normAtPlace_ringEquiv_mixedSpace_apply (w : InfinitePlace K) (a : InfiniteAdeleRing K) :
    mixedEmbedding.normAtPlace w (InfiniteAdeleRing.ringEquiv_mixedSpace K a) = ‖a w‖ := by
  by_cases hw : w.IsReal
  · rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
      mixedEmbedding.normAtPlace_apply_of_isReal hw]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero
      (map_zero _) _
  · rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
      mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp hw)]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero
      (map_zero _) _

end Embeddings

/-! ### 3. The `S`-idelic norm and the norm-one subgroup -/

section SIdeleNorm

variable {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- The unbundled real-valued `S`-idelic norm: the product of the normalized local absolute values
at all infinite places and all places in `S`. -/
def sIdeleNormAux (g : SIdeles K S) : ℝ :=
  (∏ w : InfinitePlace K, completionNormalizedAbsValue w ((g : SAdeles K S).1 w)) *
    (∏ v : S, ‖(g : SAdeles K S).2 v‖)

private lemma sIdeleNormAux_nonneg (g : SIdeles K S) : 0 ≤ sIdeleNormAux g :=
  mul_nonneg
    (Finset.prod_nonneg fun w _ ↦ by simp [completionNormalizedAbsValue_apply])
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

private lemma sIdeleNormAux_one : sIdeleNormAux (1 : SIdeles K S) = 1 := by
  simp only [sIdeleNormAux, Units.val_one, Prod.fst_one, Prod.snd_one, Pi.one_apply,
    infiniteAdeleRing_one_apply, map_one, norm_one, Finset.prod_const_one, mul_one]

private lemma sIdeleNormAux_mul (g h : SIdeles K S) :
    sIdeleNormAux (g * h) = sIdeleNormAux g * sIdeleNormAux h := by
  simp only [sIdeleNormAux, Units.val_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply,
    infiniteAdeleRing_mul_apply, map_mul, norm_mul, Finset.prod_mul_distrib]
  ring

/-- The `S`-idelic norm homomorphism `SIdeles K S →* ℝ≥0ˣ`, given by the product of normalized
local absolute values across all infinite places and all finite places in `S`. -/
def sIdeleNorm : SIdeles K S →* ℝ≥0ˣ :=
  MonoidHom.toHomUnits
    { toFun g := (sIdeleNormAux g).toNNReal
      map_one' := by rw [sIdeleNormAux_one, Real.toNNReal_one]
      map_mul' g h := by rw [sIdeleNormAux_mul, Real.toNNReal_mul (sIdeleNormAux_nonneg g)] }

/-- The real value of `sIdeleNorm g` is the product of the normalized absolute values at all
infinite places and all places in `S`. -/
theorem coe_sIdeleNorm (g : SIdeles K S) :
    ((sIdeleNorm g : ℝ≥0) : ℝ) =
      (∏ w : InfinitePlace K, completionNormalizedAbsValue w ((g : SAdeles K S).1 w)) *
        (∏ v : S, ‖(g : SAdeles K S).2 v‖) :=
  Real.coe_toNNReal _ (sIdeleNormAux_nonneg g)

/-- The `S`-idelic norm of any `S`-idele is strictly positive. -/
theorem sIdeleNorm_pos (g : SIdeles K S) : 0 < ((sIdeleNorm g : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (Units.zero_lt (sIdeleNorm g))

private lemma continuous_sIdeleNormAux : Continuous (sIdeleNormAux (K := K) (S := S)) := by
  refine Continuous.mul ?_ ?_
  · refine continuous_finsetProd _ fun w _ ↦ ?_
    exact (continuous_completionNormalizedAbsValue w).comp
      (((continuous_apply w).comp continuous_fst).comp Units.continuous_val)
  · refine continuous_finsetProd _ fun v _ ↦ ?_
    exact continuous_norm.comp
      (((continuous_apply v).comp continuous_snd).comp Units.continuous_val)

/-- The `S`-idelic norm `sIdeleNorm : SIdeles K S →* ℝ≥0ˣ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_sIdeleNorm : Continuous (sIdeleNorm (K := K) (S := S)) := by
  have h : Continuous fun g : SIdeles K S ↦ (sIdeleNorm g : ℝ≥0) :=
    continuous_real_toNNReal.comp continuous_sIdeleNormAux
  exact Units.continuous_iff.mpr ⟨h, (h.comp continuous_inv).congr fun g ↦ by simp⟩

/-- **The `S`-unit product formula on `S`-ideles**: every `S`-unit has `S`-idelic norm `1`. -/
@[simp]
theorem sIdeleNorm_sUnitToSIdele (ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    sIdeleNorm (sUnitToSIdele K S ξ) = 1 := by
  have hξ : ((ξ : Kˣ) : K) ≠ 0 := (ξ : Kˣ).ne_zero
  have hinf (w : InfinitePlace K) :
      completionNormalizedAbsValue w (((sUnitToSIdele K S ξ : SAdeles K S).1 w)) =
        w ((ξ : Kˣ) : K) ^ w.mult := by
    rw [coe_sUnitToSIdele_fst, InfiniteAdeleRing.algebraMap_apply,
      ← Completion.algebraMap_apply_eq_coe, completionNormalizedAbsValue_algebraMap]
  have hfin (v : S) :
      ‖((sUnitToSIdele K S ξ : SAdeles K S).2 v)‖ =
        FinitePlace.mk v.1 ((ξ : Kˣ) : K) := by
    rw [coe_sUnitToSIdele_snd, FinitePlace.mk_apply]
    rfl
  have hpos_inf (w : InfinitePlace K) : 0 < w ((ξ : Kˣ) : K) ^ w.mult :=
    pow_pos (InfinitePlace.pos_iff.mpr hξ) _
  have hpos_fin (v : S) : 0 < FinitePlace.mk v.1 ((ξ : Kˣ) : K) :=
    FinitePlace.pos_iff.mpr hξ
  have hprod_pos :
      0 < (∏ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult) *
        (∏ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K)) :=
    mul_pos (Finset.prod_pos fun w _ ↦ hpos_inf w) (Finset.prod_pos fun v _ ↦ hpos_fin v)
  have hlog :
      Real.log ((∏ w : InfinitePlace K, w ((ξ : Kˣ) : K) ^ w.mult) *
        (∏ v : S, FinitePlace.mk v.1 ((ξ : Kˣ) : K))) = 0 := by
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hpos_inf w).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hpos_fin v).ne'),
      Real.log_prod (fun w _ ↦ (hpos_inf w).ne'),
      Real.log_prod (fun v _ ↦ (hpos_fin v).ne')]
    simp_rw [Real.log_pow]
    exact TauCeti.NumberField.SUnit.sum_mult_mul_log_add_sum_log_finitePlace S ξ
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm, Units.val_one, NNReal.coe_one]
  simp_rw [hinf, hfin]
  rw [← Real.exp_log hprod_pos, hlog, Real.exp_zero]

variable (K) in
/-- The norm-one subgroup `𝕀_{K,S}¹ = ker (sIdeleNorm)` of `SIdeles K S`. -/
def sIdelesNormOne (S : Finset (HeightOneSpectrum (𝓞 K))) : Subgroup (SIdeles K S) :=
  (sIdeleNorm (K := K) (S := S)).ker

/-- Membership in `sIdelesNormOne K S` is having `S`-idelic norm `1`. -/
@[simp]
theorem mem_sIdelesNormOne_iff {g : SIdeles K S} :
    g ∈ sIdelesNormOne K S ↔ sIdeleNorm g = 1 :=
  Iff.rfl

/-- The norm-one subgroup `sIdelesNormOne K S` is a closed subset of `SIdeles K S`. -/
theorem isClosed_sIdelesNormOne : IsClosed (sIdelesNormOne K S : Set (SIdeles K S)) :=
  isClosed_eq continuous_sIdeleNorm continuous_const

end SIdeleNorm

/-! ### 4. Continuous homomorphic section and norm splitting -/

section Section

variable (K) in
private def sIdeleNormSectionHom (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ℝ≥0 →* SAdeles K S where
  toFun t :=
    (fun w : InfinitePlace K ↦
        Completion.ofReal w (((t : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹))),
      fun _ : S ↦ 1)
  map_one' := by
    apply Prod.ext
    · funext w
      simp only [Prod.fst_one, infiniteAdeleRing_one_apply, NNReal.coe_one, Real.one_rpow, map_one]
    · funext v
      rfl
  map_mul' s t := by
    apply Prod.ext
    · funext w
      simp only [Prod.fst_mul, infiniteAdeleRing_mul_apply, NNReal.coe_mul,
        Real.mul_rpow (NNReal.coe_nonneg s) (NNReal.coe_nonneg t), map_mul]
    · funext v
      simp

private lemma continuous_sIdeleNormSectionHom (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Continuous (sIdeleNormSectionHom K S) := by
  refine Continuous.prodMk ?_ continuous_const
  refine continuous_pi fun w ↦ ?_
  have hrpow : Continuous fun t : ℝ≥0 ↦ (t : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) :=
    (NNReal.continuous_coe.comp (NNReal.continuous_rpow_const (by positivity))).congr fun t ↦
      NNReal.coe_rpow t _
  exact (Completion.continuous_ofReal w).comp hrpow

variable (K) in
/-- The continuous homomorphic section `ℝ≥0ˣ →ₜ* SIdeles K S` of `sIdeleNorm`, placing
`t ^ [K : ℚ]⁻¹` at every infinite place and `1` at every finite place in `S`. -/
def sIdeleNormSection (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ≥0ˣ →ₜ* SIdeles K S where
  toMonoidHom := Units.map (sIdeleNormSectionHom K S)
  continuous_toFun := Continuous.units_map _ (continuous_sIdeleNormSectionHom S)

variable {S : Finset (HeightOneSpectrum (𝓞 K))}

/-- At an infinite place `w`, `sIdeleNormSection K S t` has coordinate `t ^ [K : ℚ]⁻¹`. -/
@[simp]
theorem coe_sIdeleNormSection_fst (t : ℝ≥0ˣ) (w : InfinitePlace K) :
    ((sIdeleNormSection K S t : SAdeles K S).1 w) =
      Completion.ofReal w (((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹)) := by
  rfl

/-- At a finite place `v ∈ S`, `sIdeleNormSection K S t` has coordinate `1`. -/
@[simp]
theorem coe_sIdeleNormSection_snd (t : ℝ≥0ˣ) (v : S) :
    ((sIdeleNormSection K S t : SAdeles K S).2 v) = 1 := by
  rfl

/-- The section `sIdeleNormSection K S` is a right inverse to `sIdeleNorm`. -/
@[simp]
theorem sIdeleNorm_sIdeleNormSection (t : ℝ≥0ˣ) :
    sIdeleNorm (sIdeleNormSection K S t) = t := by
  apply Units.ext
  apply NNReal.eq
  rw [coe_sIdeleNorm]
  simp only [coe_sIdeleNormSection_fst, coe_sIdeleNormSection_snd, norm_one,
    Finset.prod_const_one, mul_one, completionNormalizedAbsValue_ofReal]
  have hnonneg : 0 ≤ ((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by positivity
  simp_rw [abs_of_nonneg hnonneg, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), Real.rpow_one]

/-- The `S`-idelic norm `sIdeleNorm : SIdeles K S →* ℝ≥0ˣ` is surjective. -/
theorem sIdeleNorm_surjective : Function.Surjective (sIdeleNorm (K := K) (S := S)) :=
  Function.RightInverse.surjective (sIdeleNorm_sIdeleNormSection (K := K) (S := S))

/-- The local norm of `sIdeleNormSection K S t` at every infinite place `w` is `t ^ [K : ℚ]⁻¹`. -/
theorem norm_sIdeleNormSection_fst (t : ℝ≥0ˣ) (w : InfinitePlace K) :
    ‖((sIdeleNormSection K S t : SAdeles K S).1 w)‖ =
      ((t : ℝ≥0) : ℝ) ^ ((Module.finrank ℚ K : ℝ)⁻¹) := by
  rw [coe_sIdeleNormSection_fst, Completion.norm_ofReal, abs_of_nonneg (by positivity)]

/-- Every `S`-idele factors as the image of its norm under `sIdeleNormSection K S` times a
norm-one `S`-idele. -/
theorem sIdele_eq_section_mul_normOne (g : SIdeles K S) :
    g = sIdeleNormSection K S (sIdeleNorm g) *
        (g * (sIdeleNormSection K S (sIdeleNorm g))⁻¹) ∧
      g * (sIdeleNormSection K S (sIdeleNorm g))⁻¹ ∈ sIdelesNormOne K S := by
  refine ⟨?_, ?_⟩
  · rw [mul_left_comm, mul_inv_cancel, mul_one]
  · simp [mem_sIdelesNormOne_iff]

end Section

/-! ### 5. Uniform bounds on compact sets and compact fundamental set for `S`-units -/

section CompactFundamentalSet

variable {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma sIdele_fst_mul_inv (g : SIdeles K S) (w : InfinitePlace K) :
    (g : SAdeles K S).1 w * ((g⁻¹ : SIdeles K S) : SAdeles K S).1 w = 1 :=
  congrArg (fun z : SAdeles K S ↦ z.1 w) g.val_inv

private lemma sIdele_snd_mul_inv (g : SIdeles K S) (v : S) :
    (g : SAdeles K S).2 v * ((g⁻¹ : SIdeles K S) : SAdeles K S).2 v = 1 :=
  congrArg (fun z : SAdeles K S ↦ z.2 v) g.val_inv

private lemma sIdele_fst_ne_zero (g : SIdeles K S) (w : InfinitePlace K) :
    (g : SAdeles K S).1 w ≠ 0 := by
  intro h
  have h1 := sIdele_fst_mul_inv g w
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private lemma sIdele_snd_ne_zero (g : SIdeles K S) (v : S) :
    (g : SAdeles K S).2 v ≠ 0 := by
  intro h
  have h1 := sIdele_snd_mul_inv g v
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

private lemma norm_sIdele_inv_fst (g : SIdeles K S) (w : InfinitePlace K) :
    ‖((g⁻¹ : SIdeles K S) : SAdeles K S).1 w‖ = ‖(g : SAdeles K S).1 w‖⁻¹ := by
  have hmul : ‖(g : SAdeles K S).1 w‖ * ‖((g⁻¹ : SIdeles K S) : SAdeles K S).1 w‖ = 1 := by
    rw [← norm_mul, sIdele_fst_mul_inv g w, norm_one]
  exact eq_inv_of_mul_eq_one_right hmul

private lemma norm_sIdele_inv_snd (g : SIdeles K S) (v : S) :
    ‖((g⁻¹ : SIdeles K S) : SAdeles K S).2 v‖ = ‖(g : SAdeles K S).2 v‖⁻¹ := by
  have hmul : ‖(g : SAdeles K S).2 v‖ * ‖((g⁻¹ : SIdeles K S) : SAdeles K S).2 v‖ = 1 := by
    rw [← norm_mul, sIdele_snd_mul_inv g v, norm_one]
  exact eq_inv_of_mul_eq_one_right hmul

/-- Any compact subset of `SIdeles K S` admits uniform positive lower and upper bounds on all local
norms across all infinite places and all places in `S`. -/
theorem exists_pos_bounds_of_isCompact_sIdeles {E : Set (SIdeles K S)} (hE : IsCompact E) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ g ∈ E,
      (∀ w : InfinitePlace K, c₁ ≤ ‖(g : SAdeles K S).1 w‖ ∧ ‖(g : SAdeles K S).1 w‖ ≤ c₂) ∧
      (∀ v : S, c₁ ≤ ‖(g : SAdeles K S).2 v‖ ∧ ‖(g : SAdeles K S).2 v‖ ≤ c₂) := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 1, zero_lt_one, le_rfl, fun _ h ↦ h.elim⟩
  let f : InfinitePlace K ⊕ S → SIdeles K S → ℝ :=
    Sum.elim (fun w g ↦ ‖(g : SAdeles K S).1 w‖) (fun v g ↦ ‖(g : SAdeles K S).2 v‖)
  have hf_cont (i : InfinitePlace K ⊕ S) : Continuous (f i) := by
    cases i with
    | inl w =>
        exact continuous_norm.comp
          (((continuous_apply w).comp continuous_fst).comp Units.continuous_val)
    | inr v =>
        exact continuous_norm.comp
          (((continuous_apply v).comp continuous_snd).comp Units.continuous_val)
  have hf_pos (i : InfinitePlace K ⊕ S) (g : SIdeles K S) : 0 < f i g := by
    cases i with
    | inl w => exact norm_pos_iff.mpr (sIdele_fst_ne_zero g w)
    | inr v => exact norm_pos_iff.mpr (sIdele_snd_ne_zero g v)
  have hmin (i : InfinitePlace K ⊕ S) : ∃ g ∈ E, ∀ x ∈ E, f i g ≤ f i x := by
    obtain ⟨g, hg, hmin⟩ := hE.exists_isMinOn hne (hf_cont i).continuousOn
    exact ⟨g, hg, fun x hx ↦ hmin hx⟩
  have hmax (i : InfinitePlace K ⊕ S) : ∃ g ∈ E, ∀ x ∈ E, f i x ≤ f i g := by
    obtain ⟨g, hg, hmax⟩ := hE.exists_isMaxOn hne (hf_cont i).continuousOn
    exact ⟨g, hg, fun x hx ↦ hmax hx⟩
  choose gmin hgmin hle_min using hmin
  choose gmax hgmax hle_max using hmax
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have huniv : (Finset.univ : Finset (InfinitePlace K ⊕ S)).Nonempty :=
    ⟨Sum.inl w₀, Finset.mem_univ _⟩
  let c₁ : ℝ := Finset.univ.inf' huniv fun i ↦ f i (gmin i)
  let c₂ : ℝ := Finset.univ.sup' huniv fun i ↦ f i (gmax i)
  have hc₁_pos : 0 < c₁ :=
    (Finset.lt_inf'_iff huniv).mpr fun i _ ↦ hf_pos i (gmin i)
  obtain ⟨g₀, hg₀⟩ := hne
  have hc₁_le_c₂ : c₁ ≤ c₂ := by
    calc c₁ ≤ f (Sum.inl w₀) (gmin (Sum.inl w₀)) :=
          Finset.inf'_le (fun i ↦ f i (gmin i)) (Finset.mem_univ _)
      _ ≤ f (Sum.inl w₀) g₀ := hle_min (Sum.inl w₀) g₀ hg₀
      _ ≤ f (Sum.inl w₀) (gmax (Sum.inl w₀)) := hle_max (Sum.inl w₀) g₀ hg₀
      _ ≤ c₂ := Finset.le_sup' (fun i ↦ f i (gmax i)) (Finset.mem_univ _)
  refine ⟨c₁, c₂, hc₁_pos, hc₁_le_c₂, fun g hg ↦ ⟨fun w ↦ ⟨?_, ?_⟩, fun v ↦ ⟨?_, ?_⟩⟩⟩
  · exact (Finset.inf'_le (fun i ↦ f i (gmin i)) (Finset.mem_univ (Sum.inl w))).trans
      (hle_min (Sum.inl w) g hg)
  · exact (hle_max (Sum.inl w) g hg).trans
      (Finset.le_sup' (fun i ↦ f i (gmax i)) (Finset.mem_univ (Sum.inl w)))
  · exact (Finset.inf'_le (fun i ↦ f i (gmin i)) (Finset.mem_univ (Sum.inr v))).trans
      (hle_min (Sum.inr v) g hg)
  · exact (hle_max (Sum.inr v) g hg).trans
      (Finset.le_sup' (fun i ↦ f i (gmax i)) (Finset.mem_univ (Sum.inr v)))

omit [NumberField K] in
private lemma isCompact_closedBall_infiniteCompletion (w : InfinitePlace K) (r : ℝ) :
    IsCompact (Metric.closedBall (0 : w.Completion) r) := by
  by_cases hw : w.IsReal
  · let e := InfinitePlace.Completion.isometryEquivRealOfIsReal hw
    have he0 : e 0 = 0 := map_zero (Completion.extensionEmbeddingOfIsReal hw)
    have heq : Metric.closedBall (0 : w.Completion) r = e ⁻¹' Metric.closedBall 0 r := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
        e.isometry.norm_map_of_map_zero he0]
    rw [heq]
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 r)
  · let e := InfinitePlace.Completion.isometryEquivComplexOfIsComplex
      (InfinitePlace.not_isReal_iff_isComplex.mp hw)
    have he0 : e 0 = 0 := map_zero (Completion.extensionEmbedding w)
    have heq : Metric.closedBall (0 : w.Completion) r = e ⁻¹' Metric.closedBall 0 r := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
        e.isometry.norm_map_of_map_zero he0]
    rw [heq]
    exact e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 r)

private lemma isCompact_closedBall_adicCompletion (v : HeightOneSpectrum (𝓞 K)) (r : ℝ) :
    IsCompact (Metric.closedBall (0 : v.adicCompletion K) r) := by
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have hq : 1 < (v.asIdeal.absNorm : ℝ) := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt r hq
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective K (WithZero.exp (k : ℤ))
  have ha0 : a ≠ 0 := (Valued.v).ne_zero_iff.mp (by rw [ha]; exact WithZero.exp_ne_zero)
  have hnorm_a : ‖a‖ = (v.asIdeal.absNorm : ℝ) ^ k := by
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v ha0, ha, WithZero.log_exp,
      zpow_natCast]
  have hsub : Metric.closedBall (0 : v.adicCompletion K) r ⊆
      (fun y : v.adicCompletion K ↦ a * y) '' (v.adicCompletionIntegers K) := by
    intro x hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha0 x⟩
    rw [SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers,
      ← Valued.toNormedField.norm_le_one_iff, norm_mul, norm_inv]
    have hxle : ‖x‖ ≤ ‖a‖ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      exact hx.trans (hnorm_a ▸ hk.le)
    calc ‖a‖⁻¹ * ‖x‖ ≤ ‖a‖⁻¹ * ‖a‖ := by gcongr
      _ = 1 := inv_mul_cancel₀ (norm_pos_iff.mpr ha0).ne'
  have himg : IsCompact
      ((fun y : v.adicCompletion K ↦ a * y) '' (v.adicCompletionIntegers K)) :=
    (isCompact_iff_compactSpace.mpr
      (inferInstanceAs (CompactSpace (v.adicCompletionIntegers K)))).image
      (continuous_const.mul continuous_id)
  exact himg.of_isClosed_subset Metric.isClosed_closedBall hsub

private lemma exp_bounds_of_pow_exp_bounds {a R : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hm : 1 ≤ m)
    (hlo : Real.exp (-R) ≤ a ^ m) (hhi : a ^ m ≤ Real.exp R) :
    Real.exp (-R) ≤ a ∧ a ≤ Real.exp R := by
  constructor
  · by_contra hlt
    push Not at hlt
    have ha1 : a ≤ 1 := hlt.le.trans (Real.exp_le_one_iff.mpr (by linarith))
    have hpow : a ^ m ≤ a := by
      simpa using pow_le_pow_of_le_one ha ha1 hm
    linarith
  · by_contra hlt
    push Not at hlt
    have h1a : 1 ≤ a := (Real.one_le_exp hR).trans hlt.le
    have hpow : a ≤ a ^ m := by
      simpa using pow_le_pow_right₀ h1a hm
    linarith

/-- **Compact fundamental set for the `S`-unit action on `sIdelesNormOne K S`**:
there exist a compact set `E ⊆ sIdelesNormOne K S` and positive constants `0 < c₁ ≤ c₂` such that
every `S`-idele of norm `1` can be translated into `E` by an `S`-unit, and every element of `E`
has all local norms in `[c₁, c₂]`. -/
theorem exists_compact_fundamentalSet_sIdelesNormOne :
    ∃ (E : Set (SIdeles K S)) (c₁ c₂ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧
      IsCompact E ∧
      (∀ g ∈ E, g ∈ sIdelesNormOne K S) ∧
      (∀ g ∈ sIdelesNormOne K S,
        ∃ ξ : (S : Set (HeightOneSpectrum (𝓞 K))).unit K,
          sUnitToSIdele K S ξ * g ∈ E) ∧
      (∀ g ∈ E,
        (∀ w : InfinitePlace K, c₁ ≤ ‖(g : SAdeles K S).1 w‖ ∧ ‖(g : SAdeles K S).1 w‖ ≤ c₂) ∧
        (∀ v : S, c₁ ≤ ‖(g : SAdeles K S).2 v‖ ∧ ‖(g : SAdeles K S).2 v‖ ≤ c₂)) := by
  classical
  obtain ⟨R, hR, happrox⟩ := TauCeti.NumberField.SUnit.exists_forall_abs_log_sub_le S
  let c₁ : ℝ := Real.exp (-R)
  let c₂ : ℝ := Real.exp R
  have hc₁_pos : 0 < c₁ := Real.exp_pos (-R)
  have hc₁_le_c₂ : c₁ ≤ c₂ := Real.exp_le_exp.mpr (by linarith)
  let E : Set (SIdeles K S) :=
    {g | g ∈ sIdelesNormOne K S ∧
      (∀ w : InfinitePlace K, c₁ ≤ ‖(g : SAdeles K S).1 w‖ ∧ ‖(g : SAdeles K S).1 w‖ ≤ c₂) ∧
      (∀ v : S, c₁ ≤ ‖(g : SAdeles K S).2 v‖ ∧ ‖(g : SAdeles K S).2 v‖ ≤ c₂)}
  -- Compact box in `SAdeles K S` bounding both `g` and `g⁻¹`.
  let Binf : Set (InfiniteAdeleRing K) :=
    Set.univ.pi fun w : InfinitePlace K ↦ Metric.closedBall (0 : w.Completion) c₂
  let Bfin : Set (FiniteSAdeles K S) :=
    Set.univ.pi fun v : S ↦ Metric.closedBall (0 : v.1.adicCompletion K) c₂
  let B : Set (SAdeles K S) := Binf ×ˢ Bfin
  have hB : IsCompact B :=
    (isCompact_univ_pi fun w ↦ isCompact_closedBall_infiniteCompletion w c₂).prod
      (isCompact_univ_pi fun v ↦ isCompact_closedBall_adicCompletion v.1 c₂)
  have hE_closed : IsClosed E := by
    have hinf_closed : IsClosed {g : SIdeles K S | ∀ w : InfinitePlace K,
        c₁ ≤ ‖(g : SAdeles K S).1 w‖ ∧ ‖(g : SAdeles K S).1 w‖ ≤ c₂} := by
      have : {g : SIdeles K S | ∀ w : InfinitePlace K,
          c₁ ≤ ‖(g : SAdeles K S).1 w‖ ∧ ‖(g : SAdeles K S).1 w‖ ≤ c₂} =
          ⋂ w : InfinitePlace K,
            ({g : SIdeles K S | c₁ ≤ ‖(g : SAdeles K S).1 w‖} ∩
             {g : SIdeles K S | ‖(g : SAdeles K S).1 w‖ ≤ c₂}) := by
        ext g
        simp
      rw [this]
      refine isClosed_iInter fun w ↦ ?_
      have hcw : Continuous fun g : SIdeles K S ↦ ‖(g : SAdeles K S).1 w‖ :=
        continuous_norm.comp (((continuous_apply w).comp continuous_fst).comp Units.continuous_val)
      exact (isClosed_le continuous_const hcw).inter (isClosed_le hcw continuous_const)
    have hfin_closed : IsClosed {g : SIdeles K S | ∀ v : S,
        c₁ ≤ ‖(g : SAdeles K S).2 v‖ ∧ ‖(g : SAdeles K S).2 v‖ ≤ c₂} := by
      have : {g : SIdeles K S | ∀ v : S,
          c₁ ≤ ‖(g : SAdeles K S).2 v‖ ∧ ‖(g : SAdeles K S).2 v‖ ≤ c₂} =
          ⋂ v : S,
            ({g : SIdeles K S | c₁ ≤ ‖(g : SAdeles K S).2 v‖} ∩
             {g : SIdeles K S | ‖(g : SAdeles K S).2 v‖ ≤ c₂}) := by
        ext g
        simp
      rw [this]
      refine isClosed_iInter fun v ↦ ?_
      have hcv : Continuous fun g : SIdeles K S ↦ ‖(g : SAdeles K S).2 v‖ :=
        continuous_norm.comp (((continuous_apply v).comp continuous_snd).comp Units.continuous_val)
      exact (isClosed_le continuous_const hcv).inter (isClosed_le hcv continuous_const)
    exact isClosed_sIdelesNormOne.inter (hinf_closed.inter hfin_closed)
  have hE_sub : E ⊆ Units.embedProduct (SAdeles K S) ⁻¹'
      (B ×ˢ (MulOpposite.opHomeomorph.symm ⁻¹' B)) := by
    intro g hg
    have hc₁_inv : c₁⁻¹ = c₂ := by simp [c₁, c₂, Real.exp_neg]
    refine ⟨⟨fun w _ ↦ ?_, fun v _ ↦ ?_⟩, ⟨fun w _ ↦ ?_, fun v _ ↦ ?_⟩⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using (hg.2.1 w).2
    · simpa [Metric.mem_closedBall, dist_zero_right] using (hg.2.2 v).2
    · simp only [MulOpposite.opHomeomorph_symm_apply, MulOpposite.unop_op,
        Units.embedProduct_apply, Metric.mem_closedBall, dist_zero_right]
      change ‖((g⁻¹ : SIdeles K S) : SAdeles K S).1 w‖ ≤ c₂
      rw [norm_sIdele_inv_fst, ← hc₁_inv]
      exact inv_anti₀ hc₁_pos (hg.2.1 w).1
    · simp only [MulOpposite.opHomeomorph_symm_apply, MulOpposite.unop_op,
        Units.embedProduct_apply, Metric.mem_closedBall, dist_zero_right]
      change ‖((g⁻¹ : SIdeles K S) : SAdeles K S).2 v‖ ≤ c₂
      rw [norm_sIdele_inv_snd, ← hc₁_inv]
      exact inv_anti₀ hc₁_pos (hg.2.2 v).1
  have hE_compact : IsCompact E :=
    (Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hB.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hB))).of_isClosed_subset
      hE_closed hE_sub
  refine ⟨E, c₁, c₂, hc₁_pos, hc₁_le_c₂, hE_compact, fun _ hg ↦ hg.1, ?_, fun _ hg ↦ hg.2⟩
  intro g hg
  -- Apply cocompactness of the `S`-unit logarithmic lattice to `-log |g_v|_v`.
  let z : InfinitePlace K → ℝ := fun w ↦
    -Real.log (completionNormalizedAbsValue w ((g : SAdeles K S).1 w))
  let z' : HeightOneSpectrum (𝓞 K) → ℝ := fun v ↦
    if hv : v ∈ S then -Real.log ‖(g : SAdeles K S).2 ⟨v, hv⟩‖ else 0
  have hpos_inf (w : InfinitePlace K) :
      0 < completionNormalizedAbsValue w ((g : SAdeles K S).1 w) := by
    rw [completionNormalizedAbsValue_apply]
    exact pow_pos (norm_pos_iff.mpr (sIdele_fst_ne_zero g w)) _
  have hpos_fin (v : S) : 0 < ‖(g : SAdeles K S).2 v‖ :=
    norm_pos_iff.mpr (sIdele_snd_ne_zero g v)
  have hsum_zero : ∑ w : InfinitePlace K, z w + ∑ v ∈ S, z' v = 0 := by
    have hnorm1 :
        (∏ w : InfinitePlace K, completionNormalizedAbsValue w ((g : SAdeles K S).1 w)) *
          (∏ v : S, ‖(g : SAdeles K S).2 v‖) = 1 := by
      rw [← coe_sIdeleNorm, mem_sIdelesNormOne_iff.mp hg, Units.val_one, NNReal.coe_one]
    have hlog1 := congrArg Real.log hnorm1
    rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (hpos_inf w).ne')
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ (hpos_fin v).ne'),
      Real.log_prod (fun w _ ↦ (hpos_inf w).ne'),
      Real.log_prod (fun v _ ↦ (hpos_fin v).ne'),
      Real.log_one] at hlog1
    have hfin_sum : ∑ v ∈ S, z' v = -∑ v : S, Real.log ‖(g : SAdeles K S).2 v‖ := by
      rw [← Finset.sum_coe_sort S]
      simp only [z', Finset.coe_mem, ↓reduceDIte, Finset.sum_neg_distrib]
    have hinf_sum : ∑ w : InfinitePlace K, z w =
        -∑ w : InfinitePlace K,
          Real.log (completionNormalizedAbsValue w ((g : SAdeles K S).1 w)) := by
      simp [z, Finset.sum_neg_distrib]
    linarith
  obtain ⟨ξ, hξ_inf, hξ_fin⟩ := happrox z z' hsum_zero
  refine ⟨ξ, ?_, fun w ↦ ?_, fun v ↦ ?_⟩
  · rw [mem_sIdelesNormOne_iff, map_mul, sIdeleNorm_sUnitToSIdele, one_mul]
    exact mem_sIdelesNormOne_iff.mp hg
  · have hξ0 : ((ξ : Kˣ) : K) ≠ 0 := (ξ : Kˣ).ne_zero
    have hval :
        completionNormalizedAbsValue w
            (((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1 w) =
          w ((ξ : Kˣ) : K) ^ w.mult *
            completionNormalizedAbsValue w ((g : SAdeles K S).1 w) := by
      rw [Units.val_mul, Prod.fst_mul, infiniteAdeleRing_mul_apply, map_mul,
        coe_sUnitToSIdele_fst, InfiniteAdeleRing.algebraMap_apply,
        ← Completion.algebraMap_apply_eq_coe, completionNormalizedAbsValue_algebraMap]
    have hlog_eq :
        Real.log (completionNormalizedAbsValue w
            (((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1 w)) =
          w.mult * Real.log (w ((ξ : Kˣ) : K)) - z w := by
      rw [hval, Real.log_mul (pow_pos (InfinitePlace.pos_iff.mpr hξ0) _).ne' (hpos_inf w).ne',
        Real.log_pow]
      simp [z, sub_neg_eq_add]
    have habs : |Real.log (completionNormalizedAbsValue w
        (((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1 w))| ≤ R := by
      rw [hlog_eq]
      exact hξ_inf w
    have hpow_pos :
        0 < completionNormalizedAbsValue w
          (((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1 w) := by
      rw [hval]
      exact mul_pos (pow_pos (InfinitePlace.pos_iff.mpr hξ0) _) (hpos_inf w)
    have hbounds := abs_le.mp habs
    have hlo : c₁ ≤ ‖((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1 w‖ ^ w.mult := by
      rw [← completionNormalizedAbsValue_apply, ← Real.exp_log hpow_pos]
      exact Real.exp_le_exp.mpr hbounds.1
    have hhi : ‖((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).1 w‖ ^ w.mult ≤ c₂ := by
      rw [← completionNormalizedAbsValue_apply, ← Real.exp_log hpow_pos]
      exact Real.exp_le_exp.mpr hbounds.2
    exact exp_bounds_of_pow_exp_bounds (norm_nonneg _) hR
      (Nat.one_le_iff_ne_zero.mpr w.mult_ne_zero) hlo hhi
  · have hξ0 : ((ξ : Kˣ) : K) ≠ 0 := (ξ : Kˣ).ne_zero
    have hval :
        ‖((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).2 v‖ =
          FinitePlace.mk v.1 ((ξ : Kˣ) : K) * ‖(g : SAdeles K S).2 v‖ := by
      rw [Units.val_mul, Prod.snd_mul, Pi.mul_apply, norm_mul, coe_sUnitToSIdele_snd,
        FinitePlace.mk_apply]
      rfl
    have hlog_eq :
        Real.log ‖((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).2 v‖ =
          Real.log (FinitePlace.mk v.1 ((ξ : Kˣ) : K)) - z' v.1 := by
      rw [hval, Real.log_mul (FinitePlace.pos_iff.mpr hξ0).ne' (hpos_fin v).ne']
      simp [z', v.2, sub_neg_eq_add]
    have habs :
        |Real.log ‖((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).2 v‖| ≤ R := by
      rw [hlog_eq]
      exact hξ_fin v.1 v.2
    have hv_pos : 0 < ‖((sUnitToSIdele K S ξ * g : SIdeles K S) : SAdeles K S).2 v‖ :=
      norm_pos_iff.mpr (sIdele_snd_ne_zero _ v)
    have hbounds := abs_le.mp habs
    constructor
    · rw [← Real.exp_log hv_pos]
      exact Real.exp_le_exp.mpr hbounds.1
    · rw [← Real.exp_log hv_pos]
      exact Real.exp_le_exp.mpr hbounds.2

end CompactFundamentalSet

/-! ### 6. Denominator clearing, natural-number scaling, and rational sanity checks -/

section DenominatorClearing

variable {S : Finset (HeightOneSpectrum (𝓞 K))}

private lemma norm_natCast_lt_one_of_mem_asIdeal (v : HeightOneSpectrum (𝓞 K)) {M : ℕ}
    (hM : (M : 𝓞 K) ∈ v.asIdeal) :
    ‖(M : v.adicCompletion K)‖ < 1 := by
  have heq : (M : v.adicCompletion K) =
      FinitePlace.embedding v ((M : 𝓞 K) : K) := by
    simp
  rw [heq]
  exact (FinitePlace.norm_lt_one_iff_mem K v (M : 𝓞 K)).mpr hM

/-- **Denominator clearing on compact subsets of `FiniteSAdeles K S`**: for any compact subset
`C ⊆ FiniteSAdeles K S`, there exists a positive natural number `N` such that multiplying every
element of `C` by `N` lands in `sFiniteIntegers K S`. -/
theorem exists_pos_nat_mul_mem_sFiniteIntegers_of_isCompact
    {C : Set (FiniteSAdeles K S)} (hC : IsCompact C) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ C, ∀ v : S,
      ((N : v.1.adicCompletion K) * x v) ∈ v.1.adicCompletionIntegers K := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  let M : ℕ := ∏ v ∈ S, v.asIdeal.absNorm
  have hM_pos : 0 < M :=
    Finset.prod_pos fun v _ ↦ lt_trans zero_lt_one (HeightOneSpectrum.one_lt_absNorm v)
  have hM_lt (v : S) : ‖(M : v.1.adicCompletion K)‖ < 1 := by
    apply norm_natCast_lt_one_of_mem_asIdeal
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun w : HeightOneSpectrum (𝓞 K) ↦ w.asIdeal.absNorm)
      v.2
    dsimp only [M]
    rw [hq, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem v.1.asIdeal)
  have hbound (v : S) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ C, ‖x v‖ ≤ B := by
    obtain ⟨x₀, _, hmax⟩ := hC.exists_isMaxOn hne
      (continuous_norm.comp (continuous_apply v)).continuousOn
    exact ⟨‖x₀ v‖, norm_nonneg _, fun x hx ↦ hmax hx⟩
  choose B hB_nonneg hB_le using hbound
  have hpow (v : S) : ∃ k : ℕ, ‖(M : v.1.adicCompletion K)‖ ^ k * (B v + 1) ≤ 1 := by
    have hε : 0 < (B v + 1)⁻¹ := inv_pos.mpr (by linarith [hB_nonneg v])
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (hM_lt v)
    refine ⟨k, ?_⟩
    have hpos : 0 < B v + 1 := by linarith [hB_nonneg v]
    have := mul_le_mul_of_nonneg_right hk.le hpos.le
    rwa [inv_mul_cancel₀ hpos.ne'] at this
  choose k hk using hpow
  let kmax : ℕ := Finset.univ.sup k
  refine ⟨M ^ kmax, pow_pos hM_pos kmax, fun x hx v ↦ ?_⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff,
    Nat.cast_pow, norm_mul, norm_pow]
  have hk_le : k v ≤ kmax := Finset.le_sup (Finset.mem_univ v)
  have hpow_le : ‖(M : v.1.adicCompletion K)‖ ^ kmax ≤ ‖(M : v.1.adicCompletion K)‖ ^ k v :=
    pow_le_pow_of_le_one (norm_nonneg _) (hM_lt v).le hk_le
  calc ‖(M : v.1.adicCompletion K)‖ ^ kmax * ‖x v‖
      ≤ ‖(M : v.1.adicCompletion K)‖ ^ k v * (B v + 1) := by
        gcongr
        linarith [hB_le v x hx]
    _ ≤ 1 := hk v

private lemma natCast_ne_zero_adicCompletion (v : HeightOneSpectrum (𝓞 K))
    {N : ℕ} (hN : 0 < N) : (N : v.adicCompletion K) ≠ 0 := by
  intro h
  have hK : (N : K) = 0 :=
    (algebraMap K (v.adicCompletion K)).injective (by simpa [map_natCast] using h)
  exact hN.ne' (Nat.cast_eq_zero.mp hK)

variable (K) in
/-- Multiplication by a positive natural number `N` as a self-homeomorphism of
`FiniteSAdeles K S`. -/
def natScaleFiniteSAdeles (S : Finset (HeightOneSpectrum (𝓞 K))) (N : ℕ) (hN : 0 < N) :
    FiniteSAdeles K S ≃ₜ FiniteSAdeles K S where
  toFun x v := (N : v.1.adicCompletion K) * x v
  invFun x v := (N : v.1.adicCompletion K)⁻¹ * x v
  left_inv x := funext fun v ↦
    inv_mul_cancel_left₀ (natCast_ne_zero_adicCompletion v.1 hN) (x v)
  right_inv x := funext fun v ↦
    mul_inv_cancel_left₀ (natCast_ne_zero_adicCompletion v.1 hN) (x v)
  continuous_toFun := continuous_pi fun v ↦ continuous_const.mul (continuous_apply v)
  continuous_invFun := continuous_pi fun v ↦ continuous_const.mul (continuous_apply v)

/-- Coordinatewise formula for `natScaleFiniteSAdeles K S N hN`. -/
@[simp]
theorem natScaleFiniteSAdeles_apply (N : ℕ) (hN : 0 < N) (x : FiniteSAdeles K S) (v : S) :
    natScaleFiniteSAdeles K S N hN x v = (N : v.1.adicCompletion K) * x v := by
  rfl

/-- Coordinatewise formula for `(natScaleFiniteSAdeles K S N hN).symm`. -/
@[simp]
theorem natScaleFiniteSAdeles_symm_apply (N : ℕ) (hN : 0 < N) (x : FiniteSAdeles K S) (v : S) :
    (natScaleFiniteSAdeles K S N hN).symm x v = (N : v.1.adicCompletion K)⁻¹ * x v := by
  rfl

variable (K) in
/-- The `S`-idele acting as `1` at every infinite place and as a positive natural number `N` at
every finite place in `S`. -/
def sIdeleOfPosNat (S : Finset (HeightOneSpectrum (𝓞 K))) (N : ℕ) (hN : 0 < N) :
    SIdeles K S where
  val := (1, fun v : S ↦ (N : v.1.adicCompletion K))
  inv := (1, fun v : S ↦ (N : v.1.adicCompletion K)⁻¹)
  val_inv := Prod.ext (mul_one 1) (funext fun v ↦
    mul_inv_cancel₀ (natCast_ne_zero_adicCompletion v.1 hN))
  inv_val := Prod.ext (mul_one 1) (funext fun v ↦
    inv_mul_cancel₀ (natCast_ne_zero_adicCompletion v.1 hN))

/-- The infinite component of `sIdeleOfPosNat K S N hN` is `1`. -/
@[simp]
theorem coe_sIdeleOfPosNat_fst (N : ℕ) (hN : 0 < N) :
    ((sIdeleOfPosNat K S N hN : SAdeles K S)).1 = 1 := by
  rfl

/-- The finite component of `sIdeleOfPosNat K S N hN` at `v ∈ S` is `(N : K_v)`. -/
@[simp]
theorem coe_sIdeleOfPosNat_snd (N : ℕ) (hN : 0 < N) (v : S) :
    ((sIdeleOfPosNat K S N hN : SAdeles K S)).2 v = (N : v.1.adicCompletion K) := by
  rfl

/-- The `S`-idelic norm of `sIdeleOfPosNat K S N hN` is the product of the `v`-adic norms of `N`
over `v ∈ S`. -/
theorem coe_sIdeleNorm_sIdeleOfPosNat (N : ℕ) (hN : 0 < N) :
    ((sIdeleNorm (sIdeleOfPosNat K S N hN) : ℝ≥0) : ℝ) =
      ∏ v : S, ‖(N : v.1.adicCompletion K)‖ := by
  rw [coe_sIdeleNorm]
  simp only [coe_sIdeleOfPosNat_fst, coe_sIdeleOfPosNat_snd, infiniteAdeleRing_one_apply, map_one,
    Finset.prod_const_one, one_mul]

/-- The `S`-idelic norm of `sIdeleOfPosNat K S N hN` expressed via finite-place absolute values. -/
theorem coe_sIdeleNorm_sIdeleOfPosNat_eq_prod_finitePlace (N : ℕ) (hN : 0 < N) :
    ((sIdeleNorm (sIdeleOfPosNat K S N hN) : ℝ≥0) : ℝ) =
      ∏ v : S, FinitePlace.mk v.1 (N : K) := by
  rw [coe_sIdeleNorm_sIdeleOfPosNat]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [FinitePlace.mk_apply, map_natCast]

/-- The `S`-idelic norm of `sIdeleOfPosNat K S N hN` is at most `1`. -/
theorem sIdeleNorm_sIdeleOfPosNat_le_one (N : ℕ) (hN : 0 < N) :
    ((sIdeleNorm (sIdeleOfPosNat K S N hN) : ℝ≥0) : ℝ) ≤ 1 := by
  rw [coe_sIdeleNorm_sIdeleOfPosNat_eq_prod_finitePlace]
  refine Finset.prod_le_one₀ (fun v _ ↦ apply_nonneg _ _) (fun v _ ↦ ?_)
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding]
  exact HeightOneSpectrum.adicAbv_natCast_le_one K v.1 N

/-! ### Concrete non-vacuity checks for `K = ℚ`, `S = ∅` -/

/-- For `K = ℚ` and `S = ∅`, the identity `S`-idele has `S`-idelic norm `1`. -/
theorem sIdeleNorm_one_rat_empty :
    sIdeleNorm (1 : SIdeles ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ)))) = 1 :=
  map_one _

/-- For `K = ℚ` and `S = ∅`, there exists an `S`-idele of norm strictly less than `1`. -/
theorem exists_sIdele_norm_lt_one_rat :
    ∃ g : SIdeles ℚ (∅ : Finset (HeightOneSpectrum (𝓞 ℚ))),
      ((sIdeleNorm g : ℝ≥0) : ℝ) < 1 := by
  let t : ℝ≥0ˣ := Units.mk0 (1 / 2 : ℝ≥0) (by norm_num)
  refine ⟨sIdeleNormSection ℚ ∅ t, ?_⟩
  rw [sIdeleNorm_sIdeleNormSection]
  norm_num [t]

end DenominatorClearing

end NumberField.AdelicTheta
