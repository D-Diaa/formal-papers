module

public import PaperLib.LinearAlgebra.Matrix.LogDetEntropy
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Semicontinuity.Basic

import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Empirical Tuple Types, Microstate Volumes, and Annealed Almost Periodic Entropy

Reusable operator-algebraic and microstate-entropy foundations for deterministic, annealed, and
zeroth-order almost periodic (AP) entropies of unital C⋆-algebras:

1. **Open-cover infima and convergence in the large-deviations sense** (`coverInf`,
   `upperSemicontinuous_coverInf`, `ConvergesInLDSense`, `ConvergesInLDSense.upperSemicontinuous`,
   `convergesInLDSense_iff_subseq`): upper semicontinuity of open-cover infima into `EReal` and
   subsequence characterization of convergence in the large-deviations sense.
2. **Matrix-valued completely positive maps and pointwise topology** (`CPMapSpace`,
   `toMatrixFun`, `IsNormalizedCP`, `IsUnitalCP`, `matrixCongrCP`, `diagJoiningCP`): pointwise
   entrywise topology on `A →CP CStarMatrix (Fin k) (Fin k) ℂ`, Hausdorffness, continuity of
   matrix congruence $\varphi \mapsto (Q^{\mathsf{T}})^\ast \varphi(\cdot) Q^{\mathsf{T}}$, and
   block-diagonal joinings.
3. **Empirical types and typical microstate sets** (`tupleType`, `continuous_tupleType`,
   `typicalTuples`, `normTypeSet`, `unitalTypeSet`, `tupleLinearComb`, `tupleType_linearComb`,
   `exists_nhds_image_typicalTuples_subset`): continuity of $v \mapsto \Phi^\pi_v$, equivariance
   under $I_H \otimes Q$, and representation-uniform neighbourhood pullback for typical tuples.
4. **Microstate Lebesgue volume and deterministic / annealed / zeroth-order AP entropies**
   (`complexCoordEquiv`, `microstateVol`, `APSequence`, `RandomAPSequence`, `apEntropy`,
   `annealedAPEntropy`, `zerothAPEntropy`, `RandomAPConvergesLD`): upper semicontinuity of all
   three entropies, non-positivity $\mathrm{h}^0_{\boldsymbol{\pi}} \le 0$, and deterministic
   specialization $\mathrm{h}^{\mathrm{ann}}_{\boldsymbol{\pi}} = \mathrm{h}_{\boldsymbol{\pi}}$.

## Main declarations

- `AlmostPeriodicEntropy.coverInf`, `AlmostPeriodicEntropy.upperSemicontinuous_coverInf`,
  `AlmostPeriodicEntropy.ConvergesInLDSense`,
  `AlmostPeriodicEntropy.ConvergesInLDSense.upperSemicontinuous`,
  `AlmostPeriodicEntropy.convergesInLDSense_iff_subseq`.
- `AlmostPeriodicEntropy.CPMapSpace`, `AlmostPeriodicEntropy.toMatrixFun`,
  `AlmostPeriodicEntropy.IsNormalizedCP`, `AlmostPeriodicEntropy.IsUnitalCP`,
  `AlmostPeriodicEntropy.matrixCongrCP`, `AlmostPeriodicEntropy.diagJoiningCP`.
- `AlmostPeriodicEntropy.tupleType`, `AlmostPeriodicEntropy.continuous_tupleType`,
  `AlmostPeriodicEntropy.typicalTuples`, `AlmostPeriodicEntropy.normTypeSet`,
  `AlmostPeriodicEntropy.unitalTypeSet`, `AlmostPeriodicEntropy.tupleLinearComb`,
  `AlmostPeriodicEntropy.tupleType_linearComb`,
  `AlmostPeriodicEntropy.exists_nhds_image_typicalTuples_subset`.
- `AlmostPeriodicEntropy.microstateVol`, `AlmostPeriodicEntropy.APSequence`,
  `AlmostPeriodicEntropy.RandomAPSequence`, `AlmostPeriodicEntropy.apEntropy`,
  `AlmostPeriodicEntropy.annealedAPEntropy`, `AlmostPeriodicEntropy.zerothAPEntropy`,
  `AlmostPeriodicEntropy.RandomAPConvergesLD`,
  `AlmostPeriodicEntropy.upperSemicontinuous_apEntropy`,
  `AlmostPeriodicEntropy.upperSemicontinuous_annealedAPEntropy`,
  `AlmostPeriodicEntropy.upperSemicontinuous_zerothAPEntropy`,
  `AlmostPeriodicEntropy.zerothAPEntropy_le_zero`,
  `AlmostPeriodicEntropy.annealedAPEntropy_const`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter MeasureTheory

namespace AlmostPeriodicEntropy

/-! ### Open-cover infima and convergence in the large-deviations sense -/

section CoverInf

/-- Infimum of a set functional $F : \mathcal{P}(X) \to [-\infty, +\infty]$ over all cover members
$U \in \mathcal{U}$ containing $x$. -/
def coverInf {X : Type*} (𝒰 : Set (Set X)) (F : Set X → EReal) (x : X) : EReal :=
  ⨅ (U ∈ 𝒰) (_ : x ∈ U), F U

theorem coverInf_def {X : Type*} (𝒰 : Set (Set X)) (F : Set X → EReal) (x : X) :
    coverInf 𝒰 F x = ⨅ (U ∈ 𝒰) (_ : x ∈ U), F U := rfl

theorem coverInf_le {X : Type*} {𝒰 : Set (Set X)} {F : Set X → EReal} {x : X} {U : Set X}
    (hU : U ∈ 𝒰) (hx : x ∈ U) :
    coverInf 𝒰 F x ≤ F U :=
  iInf₂_le_of_le U hU (iInf_le _ hx)

theorem coverInf_mono_fun {X : Type*} (𝒰 : Set (Set X)) {F G : Set X → EReal}
    (hFG : ∀ U ∈ 𝒰, F U ≤ G U) (x : X) :
    coverInf 𝒰 F x ≤ coverInf 𝒰 G x := by
  refine le_iInf₂ fun U hU ↦ le_iInf fun hx ↦ ?_
  exact (coverInf_le hU hx).trans (hFG U hU)

/-- If every $U \in \mathcal{U}$ is open, then `coverInf 𝒰 F` is upper semicontinuous on $X$. -/
theorem upperSemicontinuous_coverInf {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) (F : Set X → EReal) :
    UpperSemicontinuous (coverInf 𝒰 F) := by
  rw [upperSemicontinuous_iff]
  intro x
  rw [upperSemicontinuousAt_iff]
  intro y hy
  simp only [coverInf, iInf_lt_iff] at hy
  rcases hy with ⟨U, hU, hxU, hFU⟩
  filter_upwards [(h𝒰 U hU).mem_nhds hxU] with x' hx'
  exact (coverInf_le hU hx').trans_lt hFU

/-- For a monotone set functional $F$, the infimum over the neighbourhood filter $\mathcal{N}(x)$
coincides with the infimum over open neighbourhoods of $x$. -/
theorem iInf_nhds_eq_coverInf_isOpen {X : Type*} [TopologicalSpace X] {F : Set X → EReal}
    (hF : Monotone F) (x : X) :
    (⨅ O ∈ 𝓝 x, F O) = coverInf {U : Set X | IsOpen U} F x := by
  apply le_antisymm
  · refine le_iInf₂ fun U hU ↦ le_iInf fun hxU ↦ ?_
    exact iInf₂_le U (hU.mem_nhds hxU)
  · refine le_iInf₂ fun O hO ↦ ?_
    rcases mem_nhds_iff.mp hO with ⟨U, hUO, hUopen, hxU⟩
    exact (coverInf_le hUopen hxU).trans (hF hUO)

/-- Convergence of a sequence of set functionals $(f_n)_{n \ge 0}$ to $f_{\mathrm{lim}}$ in the
large-deviations sense along a family $\mathcal{O} \subseteq \mathcal{P}(X)$. -/
def ConvergesInLDSense {X : Type*} (𝒪 : Set (Set X)) (f : ℕ → Set X → EReal)
    (f_lim : X → EReal) : Prop :=
  ∀ x : X,
    coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) x = f_lim x ∧
    coverInf 𝒪 (fun U ↦ Filter.liminf (fun n ↦ f n U) atTop) x = f_lim x

theorem convergesInLDSense_def {X : Type*} (𝒪 : Set (Set X)) (f : ℕ → Set X → EReal)
    (f_lim : X → EReal) :
    ConvergesInLDSense 𝒪 f f_lim =
      (∀ x : X,
        coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) x = f_lim x ∧
        coverInf 𝒪 (fun U ↦ Filter.liminf (fun n ↦ f n U) atTop) x = f_lim x) := rfl

/-- Any limit in the large-deviations sense along an open family is upper semicontinuous. -/
theorem ConvergesInLDSense.upperSemicontinuous {X : Type*} [TopologicalSpace X] {𝒪 : Set (Set X)}
    {f : ℕ → Set X → EReal} {f_lim : X → EReal} (h : ConvergesInLDSense 𝒪 f f_lim)
    (h𝒪 : ∀ U ∈ 𝒪, IsOpen U) :
    UpperSemicontinuous f_lim := by
  have heq : f_lim = coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) :=
    funext fun x ↦ ((h x).1).symm
  rw [heq]
  exact upperSemicontinuous_coverInf h𝒪 _

/-- Subsequence characterization of convergence in the large-deviations sense: $(f_n)_{n \ge 0}$
converges in the large-deviations sense to $f(x) = \inf_{U \in \mathcal{O},\, x \in U}
\limsup_n f_n(U)$ if and only if every strictly increasing subsequence $(n_j)$ produces the same
upper-limit cover infimum. -/
theorem convergesInLDSense_iff_subseq {X : Type*} (𝒪 : Set (Set X)) (f : ℕ → Set X → EReal) :
    ConvergesInLDSense 𝒪 f (coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop)) ↔
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : X,
        coverInf 𝒪 (fun U ↦ Filter.limsup (fun j ↦ f (φ j) U) atTop) x =
          coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) x := by
  constructor
  · intro h φ hφ x
    have htend : Tendsto φ atTop atTop := hφ.tendsto_atTop
    have hle_sup :
        coverInf 𝒪 (fun U ↦ Filter.limsup (fun j ↦ f (φ j) U) atTop) x ≤
          coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) x :=
      coverInf_mono_fun 𝒪
        (fun U _ ↦ htend.limsup_comp_le_limsup (u := fun n ↦ f n U)) x
    have hge_inf :
        coverInf 𝒪 (fun U ↦ Filter.liminf (fun n ↦ f n U) atTop) x ≤
          coverInf 𝒪 (fun U ↦ Filter.limsup (fun j ↦ f (φ j) U) atTop) x := by
      refine coverInf_mono_fun 𝒪 (fun U _ ↦ ?_) x
      exact (htend.liminf_le_liminf_comp (u := fun n ↦ f n U)).trans Filter.liminf_le_limsup
    have hx2 : coverInf 𝒪 (fun U ↦ Filter.liminf (fun n ↦ f n U) atTop) x =
        coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) x :=
      (h x).2
    rw [hx2] at hge_inf
    exact le_antisymm hle_sup hge_inf
  · intro hsub x
    refine ⟨rfl, ?_⟩
    have hle :
        coverInf 𝒪 (fun U ↦ Filter.liminf (fun n ↦ f n U) atTop) x ≤
          coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) x :=
      coverInf_mono_fun 𝒪 (fun _ _ ↦ Filter.liminf_le_limsup) x
    by_contra hne
    have hlt :
        coverInf 𝒪 (fun U ↦ Filter.liminf (fun n ↦ f n U) atTop) x <
          coverInf 𝒪 (fun U ↦ Filter.limsup (fun n ↦ f n U) atTop) x :=
      lt_of_le_of_ne hle hne
    have hlt' := hlt
    simp only [coverInf, iInf_lt_iff] at hlt'
    rcases hlt' with ⟨V, hV, hxV, hliminf_lt⟩
    obtain ⟨c, hliminf_c, hc_sup⟩ := exists_between hliminf_lt
    have hfreq : ∃ᶠ n in atTop, f n V < c :=
      Filter.frequently_lt_of_liminf_lt (hu := by isBoundedDefault) hliminf_c
    obtain ⟨φ, hφ_mono, hφ_lt⟩ := Filter.extraction_of_frequently_atTop hfreq
    have hlimsup_le : Filter.limsup (fun j ↦ f (φ j) V) atTop ≤ c :=
      Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun j ↦ (hφ_lt j).le)
    have hsub_le :
        coverInf 𝒪 (fun U ↦ Filter.limsup (fun j ↦ f (φ j) U) atTop) x ≤ c :=
      (coverInf_le hV hxV).trans hlimsup_le
    rw [hsub φ hφ_mono x] at hsub_le
    exact not_lt_of_ge hsub_le hc_sup

end CoverInf

/-! ### Matrix-valued completely positive maps and pointwise topology -/

section CPMapSpace

/-- Space $\mathcal{B}(A, M_k)_+$ of completely positive $\mathbb{C}$-linear maps from a
C⋆-algebra $A$ into $M_k(\mathbb{C})$, equipped with the topology of pointwise entrywise
convergence on $A$. -/
structure CPMapSpace (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (k : ℕ) where
  /-- Underlying completely positive map into `CStarMatrix (Fin k) (Fin k) ℂ`. -/
  toCP : A →CP CStarMatrix (Fin k) (Fin k) ℂ

section NonUnital

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Evaluation of $\varphi \in \mathcal{B}(A, M_k)_+$ at $a \in A$ as an ordinary matrix in
$M_k(\mathbb{C})$. -/
def toMatrixFun {k : ℕ} (φ : CPMapSpace A k) (a : A) : Matrix (Fin k) (Fin k) ℂ :=
  CStarMatrix.ofMatrix.symm (φ.toCP a)

theorem toMatrixFun_def {k : ℕ} (φ : CPMapSpace A k) (a : A) :
    toMatrixFun φ a = CStarMatrix.ofMatrix.symm (φ.toCP a) := rfl

/-- Coordinate function $(a, i, j) \mapsto \varphi(a)_{i, j}$ inducing the pointwise entrywise
topology on $\mathcal{B}(A, M_k)_+$. -/
def toEntryFun {k : ℕ} (φ : CPMapSpace A k) (a : A) (i j : Fin k) : ℂ :=
  toMatrixFun φ a i j

theorem toEntryFun_injective {k : ℕ} :
    Function.Injective (toEntryFun (A := A) (k := k)) := by
  rintro ⟨φ⟩ ⟨ψ⟩ h
  congr 1
  apply DFunLike.ext
  intro a
  apply CStarMatrix.ext
  intro i j
  exact congrFun (congrFun (congrFun h a) i) j

@[ext]
theorem CPMapSpace.ext {k : ℕ} {φ ψ : CPMapSpace A k}
    (h : ∀ a : A, ∀ i j : Fin k, toMatrixFun φ a i j = toMatrixFun ψ a i j) :
    φ = ψ := by
  apply toEntryFun_injective
  funext a i j
  exact h a i j

@[simp, grind =]
theorem toMatrixFun_add_elem {k : ℕ} (φ : CPMapSpace A k) (a b : A) :
    toMatrixFun φ (a + b) = toMatrixFun φ a + toMatrixFun φ b := by
  ext i j
  change (φ.toCP (a + b)) i j = (φ.toCP a) i j + (φ.toCP b) i j
  rw [map_add]
  rfl

@[simp, grind =]
theorem toMatrixFun_smul_elem {k : ℕ} (φ : CPMapSpace A k) (c : ℂ) (a : A) :
    toMatrixFun φ (c • a) = c • toMatrixFun φ a := by
  ext i j
  change (φ.toCP (c • a)) i j = c • (φ.toCP a) i j
  rw [map_smul]
  rfl

instance instTopologicalSpaceCPMapSpace {k : ℕ} : TopologicalSpace (CPMapSpace A k) :=
  TopologicalSpace.induced (toEntryFun (A := A) (k := k)) inferInstance

theorem continuous_toMatrixFun_entry {k : ℕ} (a : A) (i j : Fin k) :
    Continuous (fun φ : CPMapSpace A k ↦ toMatrixFun φ a i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    ((continuous_apply a).comp continuous_induced_dom))

theorem continuous_iff_toMatrixFun_entry {Y : Type*} [TopologicalSpace Y] {k : ℕ}
    {g : Y → CPMapSpace A k} :
    Continuous g ↔ ∀ (a : A) (i j : Fin k), Continuous (fun y ↦ toMatrixFun (g y) a i j) := by
  rw [continuous_induced_rng]
  simp_rw [Function.comp_def, continuous_pi_iff]
  rfl

instance instT2SpaceCPMapSpace {k : ℕ} : T2Space (CPMapSpace A k) :=
  Topology.IsEmbedding.t2Space
    ⟨Topology.IsInducing.induced (toEntryFun (A := A) (k := k)), toEntryFun_injective⟩

private lemma continuous_sum_complex {Y ι : Type*} [TopologicalSpace Y]
    (s : Finset ι) {f : ι → Y → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

instance instZeroCPMapSpace {k : ℕ} : Zero (CPMapSpace A k) :=
  ⟨⟨{ toLinearMap := 0
      map_cstarMatrix_nonneg' := fun m M _ ↦ by
        have hzero : M.map (0 : A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ) = 0 := by
          ext r s i j
          rfl
        rw [hzero] }⟩⟩

@[simp, grind =]
theorem toMatrixFun_zero {k : ℕ} (a : A) :
    toMatrixFun (0 : CPMapSpace A k) a = 0 := rfl

instance instAddCPMapSpace {k : ℕ} : Add (CPMapSpace A k) :=
  ⟨fun φ ψ ↦
    ⟨{ toLinearMap := φ.toCP.toLinearMap + ψ.toCP.toLinearMap
       map_cstarMatrix_nonneg' := fun m M hM ↦ by
         have hsum :
             M.map (φ.toCP.toLinearMap + ψ.toCP.toLinearMap) =
               M.map φ.toCP + M.map ψ.toCP := by
           ext r s i j
           rfl
         rw [hsum]
         exact add_nonneg (CompletelyPositiveMap.map_cstarMatrix_nonneg φ.toCP M hM)
           (CompletelyPositiveMap.map_cstarMatrix_nonneg ψ.toCP M hM) }⟩⟩

@[simp, grind =]
theorem toMatrixFun_add {k : ℕ} (φ ψ : CPMapSpace A k) (a : A) :
    toMatrixFun (φ + ψ) a = toMatrixFun φ a + toMatrixFun ψ a := rfl

/-- Underlying linear map of the matrix congruence
$\psi(a) = (Q^{\mathsf{T}})^\ast \varphi(a) Q^{\mathsf{T}}$. -/
def matrixCongrLinearMap {k l : ℕ} (Q : Matrix (Fin l) (Fin k) ℂ) (φ : CPMapSpace A k) :
    A →ₗ[ℂ] CStarMatrix (Fin l) (Fin l) ℂ where
  toFun a := CStarMatrix.ofMatrix ((Qᵀ)ᴴ * toMatrixFun φ a * Qᵀ)
  map_add' a b := by
    apply CStarMatrix.ext
    intro i j
    change (((Qᵀ)ᴴ * toMatrixFun φ (a + b) * Qᵀ) i j) =
      (((Qᵀ)ᴴ * toMatrixFun φ a * Qᵀ) i j) + (((Qᵀ)ᴴ * toMatrixFun φ b * Qᵀ) i j)
    rw [toMatrixFun_add_elem, Matrix.mul_add, Matrix.add_mul]
    rfl
  map_smul' c a := by
    apply CStarMatrix.ext
    intro i j
    change (((Qᵀ)ᴴ * toMatrixFun φ (c • a) * Qᵀ) i j) =
      c * (((Qᵀ)ᴴ * toMatrixFun φ a * Qᵀ) i j)
    rw [toMatrixFun_smul_elem, Matrix.mul_smul, Matrix.smul_mul]
    rfl

private lemma cstarMatrix_sum_apply {m k : ℕ} (F : Fin m → CStarMatrix (Fin k) (Fin k) ℂ)
    (i j : Fin k) :
    (∑ p : Fin m, F p) i j = ∑ p : Fin m, F p i j := by
  change (CStarMatrix.ofMatrix.symm (∑ p : Fin m, F p)) i j = _
  rw [CStarMatrix.ofMatrix_symm_apply]
  exact Matrix.sum_apply i j Finset.univ F

private lemma double_sum_factor {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [Fintype κ₂] (a : ι₁ → κ₁ → ℂ) (m : κ₁ → κ₂ → ℂ) (b : κ₂ → ι₂ → ℂ)
    (u : ι₁ → ℂ) (v : ι₂ → ℂ) :
    (∑ i : ι₁, ∑ j : ι₂, u i * (∑ r : κ₁, ∑ s : κ₂, a i r * m r s * b s j) * v j) =
      ∑ r : κ₁, ∑ s : κ₂, (∑ i : ι₁, u i * a i r) * m r s * (∑ j : ι₂, b s j * v j) := by
  calc
    _ = ∑ i : ι₁, ∑ j : ι₂, ∑ r : κ₁, ∑ s : κ₂, u i * (a i r * m r s * b s j) * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ r : κ₁, ∑ i : ι₁, ∑ s : κ₂, ∑ j : ι₂, u i * (a i r * m r s * b s j) * v j := by
          trans (∑ i : ι₁, ∑ r : κ₁, ∑ j : ι₂, ∑ s : κ₂,
              u i * (a i r * m r s * b s j) * v j)
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ r : κ₁, ∑ s : κ₂, ∑ i : ι₁, ∑ j : ι₂, (u i * a i r) * m r s * (b s j * v j) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]

private lemma quadForm_entry_eq {k l : ℕ} (X Y : CStarMatrix (Fin l) (Fin l) ℂ)
    (G : Matrix (Fin k) (Fin k) ℂ) (Q : Matrix (Fin l) (Fin k) ℂ) (ξ : Fin l → ℂ) :
    (∑ u : Fin l, ∑ v : Fin l,
        star (ξ u) * (star X * CStarMatrix.ofMatrix ((Qᵀ)ᴴ * G * Qᵀ) * Y) u v * ξ v) =
      ∑ r : Fin k, ∑ s : Fin k,
        star (∑ t : Fin l, Q t r * (∑ u : Fin l, (CStarMatrix.ofMatrix.symm X) t u * ξ u)) *
          G r s *
          (∑ t' : Fin l, Q t' s * (∑ v : Fin l, (CStarMatrix.ofMatrix.symm Y) t' v * ξ v)) := by
  let mx : Fin l → Fin l → ℂ := fun t u ↦ (CStarMatrix.ofMatrix.symm X) t u
  let my : Fin l → Fin l → ℂ := fun t' v ↦ (CStarMatrix.ofMatrix.symm Y) t' v
  let qf : Fin l → Fin k → ℂ := fun t r ↦ Q t r
  let gf : Fin k → Fin k → ℂ := fun r s ↦ G r s
  let α : Fin l → ℂ := fun t ↦ ∑ u : Fin l, mx t u * ξ u
  let β : Fin l → ℂ := fun t' ↦ ∑ v : Fin l, my t' v * ξ v
  let mcong : Fin l → Fin l → ℂ := fun t t' ↦ (((Qᵀ)ᴴ * G * Qᵀ) t t')
  have hent (u v : Fin l) :
      (star X * CStarMatrix.ofMatrix ((Qᵀ)ᴴ * G * Qᵀ) * Y) u v =
        ∑ t : Fin l, ∑ t' : Fin l, star (mx t u) * mcong t t' * my t' v := by
    let MX : Matrix (Fin l) (Fin l) ℂ := CStarMatrix.ofMatrix.symm X
    let MY : Matrix (Fin l) (Fin l) ℂ := CStarMatrix.ofMatrix.symm Y
    let MC : Matrix (Fin l) (Fin l) ℂ := (Qᵀ)ᴴ * G * Qᵀ
    have hm :
        CStarMatrix.ofMatrix.symm (star X * CStarMatrix.ofMatrix MC * Y) =
          MXᴴ * MC * MY := by
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
        CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply]
    have hu :
        (star X * CStarMatrix.ofMatrix MC * Y) u v = (MXᴴ * MC * MY) u v := by
      rw [← hm]
      rfl
    change (star X * CStarMatrix.ofMatrix MC * Y) u v = _
    rw [hu, Matrix.mul_apply]
    have hinner (t' : Fin l) :
        (MXᴴ * MC) u t' * MY t' v =
          ∑ t : Fin l, star (mx t u) * mcong t t' * my t' v := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    simp_rw [hinner]
    exact Finset.sum_comm
  simp_rw [hent]
  rw [double_sum_factor (fun u t ↦ star (mx t u)) mcong my (fun u ↦ star (ξ u)) ξ]
  have hα (t : Fin l) : (∑ u : Fin l, star (ξ u) * star (mx t u)) = star (α t) := by
    dsimp only [α]
    rw [star_sum (R := ℂ)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [star_mul]
  simp_rw [hα]
  have hmid (t t' : Fin l) :
      mcong t t' = ∑ r : Fin k, ∑ s : Fin k, star (qf t r) * gf r s * qf t' s := by
    dsimp only [mcong, qf, gf]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [hmid]
  rw [double_sum_factor (fun t r ↦ star (qf t r)) gf (fun s t' ↦ qf t' s)
    (fun t ↦ star (α t)) β]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
  have hqα : (∑ t : Fin l, star (α t) * star (qf t r)) = star (∑ t : Fin l, qf t r * α t) := by
    rw [star_sum (R := ℂ)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [star_mul]
  rw [hqα]

/-- Matrix congruence $\psi(a) = (Q^{\mathsf{T}})^\ast \varphi(a) Q^{\mathsf{T}}$ of a completely
positive map $\varphi \in \mathcal{B}(A, M_k)_+$ by $Q \in M_{\ell, k}(\mathbb{C})$. -/
def matrixCongrCP {k l : ℕ} (Q : Matrix (Fin l) (Fin k) ℂ) (φ : CPMapSpace A k) :
    CPMapSpace A l :=
  ⟨{ toLinearMap := matrixCongrLinearMap Q φ
     map_cstarMatrix_nonneg' := fun m M hM ↦ by
       by_cases hk : k = 0
       · subst hk
         have hzero : M.map (matrixCongrLinearMap Q φ) = 0 := by
           ext p q i j
           simp [matrixCongrLinearMap]
         rw [hzero]
       · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
         let i₀ : Fin k := ⟨0, hkpos⟩
         rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
         intro x
         rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
         intro ξ
         let η : Fin m → Fin k → ℂ := fun p r ↦
           ∑ t : Fin l, Q t r * (∑ u : Fin l, (CStarMatrix.ofMatrix.symm (x p)) t u * ξ u)
         let y : Fin m → CStarMatrix (Fin k) (Fin k) ℂ := fun p ↦
           CStarMatrix.ofMatrix (Matrix.of fun r c ↦ if c = i₀ then η p r else 0)
         have hMφ : 0 ≤ M.map φ.toCP :=
           CompletelyPositiveMap.map_cstarMatrix_nonneg φ.toCP M hM
         have hW : 0 ≤ ∑ p : Fin m, ∑ q : Fin m, star (y p) * (M.map φ.toCP) p q * y q :=
           (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hMφ) y
         have hW₀ :
             0 ≤ ∑ r : Fin k, ∑ s : Fin k,
               star ((Pi.single i₀ (1 : ℂ) : Fin k → ℂ) r) *
                 (∑ p : Fin m, ∑ q : Fin m, star (y p) * (M.map φ.toCP) p q * y q) r s *
                 (Pi.single i₀ (1 : ℂ) : Fin k → ℂ) s :=
           (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hW) (Pi.single i₀ 1)
         have hdiag :
             (∑ r : Fin k, ∑ s : Fin k,
                 star ((Pi.single i₀ (1 : ℂ) : Fin k → ℂ) r) *
                   (∑ p : Fin m, ∑ q : Fin m, star (y p) * (M.map φ.toCP) p q * y q) r s *
                   (Pi.single i₀ (1 : ℂ) : Fin k → ℂ) s) =
               (∑ p : Fin m, ∑ q : Fin m, star (y p) * (M.map φ.toCP) p q * y q) i₀ i₀ := by
           rw [Finset.sum_eq_single i₀]
           · rw [Finset.sum_eq_single i₀]
             · simp
             · intro s _ hs
               simp [Pi.single_eq_of_ne hs]
             · intro hi
               exact (hi (Finset.mem_univ i₀)).elim
           · intro r _ hr
             refine Finset.sum_eq_zero fun s _ ↦ ?_
             simp [Pi.single_eq_of_ne hr]
           · intro hi
             exact (hi (Finset.mem_univ i₀)).elim
         rw [hdiag] at hW₀
         have hident :
             (∑ u : Fin l, ∑ v : Fin l,
                 star (ξ u) *
                   (∑ p : Fin m, ∑ q : Fin m,
                     star (x p) * (M.map (matrixCongrLinearMap Q φ)) p q * x q) u v * ξ v) =
               (∑ p : Fin m, ∑ q : Fin m, star (y p) * (M.map φ.toCP) p q * y q) i₀ i₀ := by
           simp_rw [cstarMatrix_sum_apply, Finset.mul_sum, Finset.sum_mul]
           trans (∑ u : Fin l, ∑ p : Fin m, ∑ v : Fin l, ∑ q : Fin m,
               star (ξ u) *
                 (star (x p) * (M.map (matrixCongrLinearMap Q φ)) p q * x q) u v * ξ v)
           · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun p _ ↦ ?_
           trans (∑ u : Fin l, ∑ q : Fin m, ∑ v : Fin l,
               star (ξ u) *
                 (star (x p) * (M.map (matrixCongrLinearMap Q φ)) p q * x q) u v * ξ v)
           · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
           rw [Finset.sum_comm]
           refine Finset.sum_congr rfl fun q _ ↦ ?_
           have hq := quadForm_entry_eq (x p) (x q) (toMatrixFun φ (M p q)) Q ξ
           have hy :
               (star (y p) * (M.map φ.toCP) p q * y q) i₀ i₀ =
                 ∑ r : Fin k, ∑ s : Fin k, star (η p r) * toMatrixFun φ (M p q) r s * η q s := by
             let MYp : Matrix (Fin k) (Fin k) ℂ :=
               Matrix.of fun r c ↦ if c = i₀ then η p r else 0
             let MYq : Matrix (Fin k) (Fin k) ℂ :=
               Matrix.of fun r c ↦ if c = i₀ then η q r else 0
             have hm :
                 CStarMatrix.ofMatrix.symm (star (y p) * (M.map φ.toCP) p q * y q) =
                   MYpᴴ * toMatrixFun φ (M p q) * MYq := by
               dsimp only [y]
               rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul,
                 CStarMatrix.ofMatrix_symm_star, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
               rfl
             have hu :
                 (star (y p) * (M.map φ.toCP) p q * y q) i₀ i₀ =
                   (MYpᴴ * toMatrixFun φ (M p q) * MYq) i₀ i₀ := by
               rw [← hm]
               rfl
             rw [hu]
             simp only [MYp, MYq, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
               ite_true, Finset.sum_mul]
             exact Finset.sum_comm
           rw [hy]
           exact hq
         rwa [hident] }⟩

@[simp, grind =]
theorem toMatrixFun_matrixCongrCP {k l : ℕ} (Q : Matrix (Fin l) (Fin k) ℂ) (φ : CPMapSpace A k)
    (a : A) :
    toMatrixFun (matrixCongrCP Q φ) a = (Qᵀ)ᴴ * toMatrixFun φ a * Qᵀ := rfl

theorem toMatrixFun_matrixCongrCP_apply {k l : ℕ} (Q : Matrix (Fin l) (Fin k) ℂ)
    (φ : CPMapSpace A k) (a : A) (i j : Fin l) :
    toMatrixFun (matrixCongrCP Q φ) a i j =
      ∑ r : Fin k, ∑ s : Fin k, star (Q i r) * toMatrixFun φ a r s * Q j s := by
  simp only [toMatrixFun_matrixCongrCP, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem continuous_matrixCongrCP {k l : ℕ} (Q : Matrix (Fin l) (Fin k) ℂ) :
    Continuous (matrixCongrCP Q : CPMapSpace A k → CPMapSpace A l) := by
  rw [continuous_iff_toMatrixFun_entry]
  intro a i j
  simp_rw [toMatrixFun_matrixCongrCP_apply]
  refine continuous_sum_complex Finset.univ fun r _ ↦ ?_
  refine continuous_sum_complex Finset.univ fun s _ ↦ ?_
  exact (continuous_const.mul (continuous_toMatrixFun_entry a r s)).mul continuous_const

/-- Left block-inclusion matrix $P_1 \in M_{k + \ell, k}(\mathbb{C})$ for diagonal joinings. -/
def leftBlockProj (k l : ℕ) : Matrix (Fin (k + l)) (Fin k) ℂ :=
  Matrix.of fun idx r ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl r' => if r' = r then 1 else 0
    | Sum.inr _ => 0

/-- Right block-inclusion matrix $P_2 \in M_{k + \ell, \ell}(\mathbb{C})$ for diagonal joinings. -/
def rightBlockProj (k l : ℕ) : Matrix (Fin (k + l)) (Fin l) ℂ :=
  Matrix.of fun idx s ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl _ => 0
    | Sum.inr s' => if s' = s then 1 else 0

/-- Block-diagonal joining $a \mapsto \mathrm{diag}(\varphi_1(a), \varphi_2(a))$ of two completely
positive maps $\varphi_1 \in \mathcal{B}(A, M_k)_+$ and $\varphi_2 \in \mathcal{B}(A, M_\ell)_+$. -/
def diagJoiningCP {k l : ℕ} (φ₁ : CPMapSpace A k) (φ₂ : CPMapSpace A l) :
    CPMapSpace A (k + l) :=
  matrixCongrCP (leftBlockProj k l) φ₁ + matrixCongrCP (rightBlockProj k l) φ₂

theorem toMatrixFun_diagJoiningCP {k l : ℕ} (φ₁ : CPMapSpace A k) (φ₂ : CPMapSpace A l) (a : A) :
    toMatrixFun (diagJoiningCP φ₁ φ₂) a =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (toMatrixFun φ₁ a) 0 0 (toMatrixFun φ₂ a)) := by
  ext idx₁ idx₂
  obtain ⟨u₁, rfl⟩ := finSumFinEquiv.surjective idx₁
  obtain ⟨u₂, rfl⟩ := finSumFinEquiv.surjective idx₂
  have hadd :
      toMatrixFun (diagJoiningCP φ₁ φ₂) a (finSumFinEquiv u₁) (finSumFinEquiv u₂) =
        toMatrixFun (matrixCongrCP (leftBlockProj k l) φ₁) a
            (finSumFinEquiv u₁) (finSumFinEquiv u₂) +
          toMatrixFun (matrixCongrCP (rightBlockProj k l) φ₂) a
            (finSumFinEquiv u₁) (finSumFinEquiv u₂) := rfl
  rw [hadd, toMatrixFun_matrixCongrCP_apply, toMatrixFun_matrixCongrCP_apply]
  simp only [leftBlockProj, rightBlockProj, Matrix.of_apply, Equiv.symm_apply_apply,
    Matrix.reindex_apply]
  cases u₁ <;> cases u₂ <;> simp [Matrix.fromBlocks]

end NonUnital

section Unital

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- A completely positive map $\varphi \in \mathcal{B}(A, M_k)_+$ is normalized
($\varphi \in \Sigma_k(A)$) if $\overline{\mathrm{tr}}_k(\varphi(1)) = 1$. -/
def IsNormalizedCP {k : ℕ} (φ : CPMapSpace A k) : Prop :=
  Matrix.normTrace (toMatrixFun φ 1) = 1

theorem isNormalizedCP_def {k : ℕ} (φ : CPMapSpace A k) :
    IsNormalizedCP φ = (Matrix.normTrace (toMatrixFun φ 1) = 1) := rfl

/-- A completely positive map $\varphi \in \mathcal{B}(A, M_k)_+$ is unital
($\varphi \in \Sigma^{\mathrm{u}}_k(A)$) if $\varphi(1) = I_k$. -/
def IsUnitalCP {k : ℕ} (φ : CPMapSpace A k) : Prop :=
  toMatrixFun φ 1 = 1

theorem isUnitalCP_def {k : ℕ} (φ : CPMapSpace A k) :
    IsUnitalCP φ = (toMatrixFun φ 1 = 1) := rfl

theorem IsUnitalCP.isNormalizedCP {k : ℕ} [NeZero k] {φ : CPMapSpace A k} (hφ : IsUnitalCP φ) :
    IsNormalizedCP φ := by
  rw [IsNormalizedCP, hφ, Matrix.normTrace_one]

end Unital

end CPMapSpace

/-! ### Empirical types of vector tuples and typical microstate sets -/

section TupleLinearComb

/-- Linear combination operator $(I_H \otimes Q)(v)_i = \sum_{j=1}^k Q_{i, j} v_j$ sending
$H^k \to H^\ell$. -/
def tupleLinearComb {H : Type*} [AddCommMonoid H] [Module ℂ H] {k l : ℕ}
    (Q : Matrix (Fin l) (Fin k) ℂ) (v : Fin k → H) : Fin l → H :=
  fun i ↦ ∑ j : Fin k, Q i j • v j

theorem tupleLinearComb_def {H : Type*} [AddCommMonoid H] [Module ℂ H] {k l : ℕ}
    (Q : Matrix (Fin l) (Fin k) ℂ) (v : Fin k → H) (i : Fin l) :
    tupleLinearComb Q v i = ∑ j : Fin k, Q i j • v j := rfl

end TupleLinearComb

section EmpiricalTypes

variable {A H : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Underlying $\mathbb{C}$-linear map of the empirical tuple type $\Phi^\pi_v$. -/
def tupleTypeLinearMap (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} (v : Fin k → H) :
    A →ₗ[ℂ] CStarMatrix (Fin k) (Fin k) ℂ where
  toFun a := CStarMatrix.ofMatrix (Matrix.of fun i j ↦ ⟪v i, π a (v j)⟫_ℂ)
  map_add' a b := by
    apply CStarMatrix.ext
    intro i j
    change ⟪v i, π (a + b) (v j)⟫_ℂ = ⟪v i, π a (v j)⟫_ℂ + ⟪v i, π b (v j)⟫_ℂ
    rw [map_add, add_apply, inner_add_right]
  map_smul' c a := by
    apply CStarMatrix.ext
    intro i j
    change ⟪v i, π (c • a) (v j)⟫_ℂ = c * ⟪v i, π a (v j)⟫_ℂ
    rw [map_smul, smul_apply, inner_smul_right]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma inner_rep_star_mul (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (x y : A) (u v : H) :
    ⟪π x u, π y v⟫_ℂ = ⟪u, π (star x * y) v⟫_ℂ := by
  rw [map_mul, map_star]
  exact (ContinuousLinearMap.adjoint_inner_right (π x) u (π y v)).symm

omit [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
private lemma mul_sum_mul_complex (z₁ z₂ : ℂ) {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    z₁ * (∑ i ∈ s, f i) * z₂ = ∑ i ∈ s, z₁ * f i * z₂ := by
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Empirical type $\Phi^\pi_v \in \mathcal{B}(A, M_k)_+$ of a $k$-tuple $v \in H^k$ under a
unital $\star$-representation $\pi : A \to \mathcal{B}(H)$, with $(i, j)$-entry
$\langle v_i, \pi(a) v_j \rangle_H$. -/
def tupleType (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} (v : Fin k → H) : CPMapSpace A k :=
  ⟨{ toLinearMap := tupleTypeLinearMap π v
     map_cstarMatrix_nonneg' := fun m M hM ↦ by
       obtain ⟨N, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
       rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
       intro x
       rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
       intro ξ
       let nf : Fin m → Fin m → A := fun r q ↦ N r q
       let c : Fin m → Fin k → ℂ := fun q b ↦
         ∑ j : Fin k, (CStarMatrix.ofMatrix.symm (x q)) b j * ξ j
       let w : Fin m → H := fun r ↦
         ∑ q : Fin m, ∑ b : Fin k, c q b • π (nf r q) (v b)
       have hpos : 0 ≤ ∑ r : Fin m, (⟪w r, w r⟫_ℂ : ℂ) := by
         refine Finset.sum_nonneg fun r _ ↦ ?_
         have hsq : ((‖w r‖ : ℝ) : ℂ) ^ 2 = star ((‖w r‖ : ℝ) : ℂ) * ((‖w r‖ : ℝ) : ℂ) := by
           simp [sq]
         rw [inner_self_eq_norm_sq_to_K]
         change 0 ≤ ((‖w r‖ : ℝ) : ℂ) ^ 2
         rw [hsq]
         exact star_mul_self_nonneg ((‖w r‖ : ℝ) : ℂ)
       have hstep1 :
           (∑ r : Fin m, (⟪w r, w r⟫_ℂ : ℂ)) =
             ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin k, ∑ b : Fin k,
               star (c p a) * ⟪v a, π ((star N * N) p q) (v b)⟫_ℂ * c q b := by
         have hw (r : Fin m) :
             (⟪w r, w r⟫_ℂ : ℂ) =
               ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin k, ∑ b : Fin k,
                 star (c p a) * ⟪v a, π (star (nf r p) * nf r q) (v b)⟫_ℂ * c q b := by
           dsimp only [w]
           rw [sum_inner]
           trans (∑ p : Fin m, ∑ a : Fin k, ∑ q : Fin m, ∑ b : Fin k,
               star (c p a) * ⟪v a, π (star (nf r p) * nf r q) (v b)⟫_ℂ * c q b)
           · refine Finset.sum_congr rfl fun p _ ↦ ?_
             rw [sum_inner]
             refine Finset.sum_congr rfl fun a _ ↦ ?_
             rw [inner_sum]
             refine Finset.sum_congr rfl fun q _ ↦ ?_
             rw [inner_sum]
             refine Finset.sum_congr rfl fun b _ ↦ ?_
             rw [inner_smul_left, inner_smul_right, starRingEnd_apply,
               inner_rep_star_mul π (nf r p) (nf r q) (v a) (v b)]
             ring
           · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
         simp_rw [hw]
         calc
           _ = ∑ p : Fin m, ∑ r : Fin m, ∑ q : Fin m, ∑ a : Fin k, ∑ b : Fin k,
                 star (c p a) * ⟪v a, π (star (nf r p) * nf r q) (v b)⟫_ℂ * c q b :=
                 Finset.sum_comm
           _ = ∑ p : Fin m, ∑ q : Fin m, ∑ r : Fin m, ∑ a : Fin k, ∑ b : Fin k,
                 star (c p a) * ⟪v a, π (star (nf r p) * nf r q) (v b)⟫_ℂ * c q b := by
                 refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
           _ = ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin k, ∑ b : Fin k, ∑ r : Fin m,
                 star (c p a) * ⟪v a, π (star (nf r p) * nf r q) (v b)⟫_ℂ * c q b := by
                 refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
                 rw [Finset.sum_comm]
                 refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
           _ = _ := by
                 refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
                 refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                 let MN : Matrix (Fin m) (Fin m) A := CStarMatrix.ofMatrix.symm N
                 have hNmul :
                     (star N * N) p q = ∑ r : Fin m, star (nf r p) * nf r q := by
                   have hm : CStarMatrix.ofMatrix.symm (star N * N) = MNᴴ * MN := by
                     rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
                   have hval : (star N * N) p q = (MNᴴ * MN) p q := by
                     rw [← hm]
                     rfl
                   rw [hval, Matrix.mul_apply]
                   rfl
                 rw [hNmul, map_sum, sum_apply, inner_sum,
                   mul_sum_mul_complex (star (c p a)) (c q b)]
       have hstep2 :
           (∑ i : Fin k, ∑ j : Fin k,
               star (ξ i) *
                 (∑ p : Fin m, ∑ q : Fin m,
                   star (x p) * ((star N * N).map (tupleTypeLinearMap π v)) p q * x q) i j * ξ j) =
             ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin k, ∑ b : Fin k,
               star (c p a) * ⟪v a, π ((star N * N) p q) (v b)⟫_ℂ * c q b := by
         simp_rw [cstarMatrix_sum_apply, Finset.mul_sum, Finset.sum_mul]
         calc
           _ = ∑ p : Fin m, ∑ q : Fin m, ∑ i : Fin k, ∑ j : Fin k,
                 star (ξ i) *
                   (star (x p) * ((star N * N).map (tupleTypeLinearMap π v)) p q * x q) i j *
                   ξ j := by
                 trans (∑ i : Fin k, ∑ p : Fin m, ∑ j : Fin k, ∑ q : Fin m,
                     star (ξ i) *
                       (star (x p) * ((star N * N).map (tupleTypeLinearMap π v)) p q * x q) i j *
                       ξ j)
                 · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                 rw [Finset.sum_comm]
                 refine Finset.sum_congr rfl fun p _ ↦ ?_
                 trans (∑ i : Fin k, ∑ q : Fin m, ∑ j : Fin k,
                     star (ξ i) *
                       (star (x p) * ((star N * N).map (tupleTypeLinearMap π v)) p q * x q) i j *
                       ξ j)
                 · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
                 exact Finset.sum_comm
           _ = _ := by
                 refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
                 let G : Matrix (Fin k) (Fin k) ℂ :=
                   Matrix.of fun a b ↦ ⟪v a, π ((star N * N) p q) (v b)⟫_ℂ
                 have hmat :
                     ((star N * N).map (tupleTypeLinearMap π v)) p q =
                       CStarMatrix.ofMatrix (((1 : Matrix (Fin k) (Fin k) ℂ)ᵀ)ᴴ * G *
                         (1 : Matrix (Fin k) (Fin k) ℂ)ᵀ) := by
                   simp only [Matrix.transpose_one, Matrix.conjTranspose_one, Matrix.one_mul,
                     Matrix.mul_one]
                   rfl
                 rw [hmat, quadForm_entry_eq (x p) (x q) G 1 ξ]
                 refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                 have hca :
                     (∑ t : Fin k, (1 : Matrix (Fin k) (Fin k) ℂ) t a * c p t) = c p a := by
                   simp [Matrix.one_apply]
                 have hcb :
                     (∑ t' : Fin k, (1 : Matrix (Fin k) (Fin k) ℂ) t' b * c q t') = c q b := by
                   simp [Matrix.one_apply]
                 dsimp only [c, G] at hca hcb ⊢
                 rw [Matrix.of_apply, hca, hcb]
       rwa [hstep2, ← hstep1] }⟩

@[simp, grind =]
theorem toMatrixFun_tupleType_apply (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} (v : Fin k → H) (a : A)
    (i j : Fin k) :
    toMatrixFun (tupleType π v) a i j = ⟪v i, π a (v j)⟫_ℂ := rfl

@[grind =]
theorem toMatrixFun_tupleType_one (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} (v : Fin k → H)
    (i j : Fin k) :
    toMatrixFun (tupleType π v) 1 i j = ⟪v i, v j⟫_ℂ := by
  simp [toMatrixFun_tupleType_apply]

/-- Continuity of the empirical type map $v \mapsto \Phi^\pi_v$ from $H^k$ into
$\mathcal{B}(A, M_k)_+$. -/
theorem continuous_tupleType (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) :
    Continuous (tupleType π : (Fin k → H) → CPMapSpace A k) := by
  rw [continuous_iff_toMatrixFun_entry]
  intro a i j
  simp_rw [toMatrixFun_tupleType_apply]
  exact Continuous.inner (continuous_apply i) ((π a).continuous.comp (continuous_apply j))

/-- Set $\mathcal{X}(\pi, O) = \{v \in H^k : \Phi^\pi_v \in O\}$ of $O$-typical $k$-tuples. -/
def typicalTuples (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} (O : Set (CPMapSpace A k)) :
    Set (Fin k → H) :=
  {v : Fin k → H | tupleType π v ∈ O}

theorem typicalTuples_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} (O : Set (CPMapSpace A k)) :
    typicalTuples π O = {v : Fin k → H | tupleType π v ∈ O} := rfl

@[simp, grind =]
theorem mem_typicalTuples_iff {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {k : ℕ} {O : Set (CPMapSpace A k)}
    {v : Fin k → H} :
    v ∈ typicalTuples π O ↔ tupleType π v ∈ O := Iff.rfl

theorem typicalTuples_mono (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} {O₁ O₂ : Set (CPMapSpace A k)}
    (hO : O₁ ⊆ O₂) :
    typicalTuples π O₁ ⊆ typicalTuples π O₂ :=
  fun _ hv ↦ hO hv

theorem isOpen_typicalTuples (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k : ℕ} {O : Set (CPMapSpace A k)}
    (hO : IsOpen O) :
    IsOpen (typicalTuples π O) :=
  hO.preimage (continuous_tupleType π k)

/-- Set $\Sigma_k(\pi)$ of empirical types of normalized $k$-tuples ($\sum_i \|v_i\|^2 = k$). -/
def normTypeSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) : Set (CPMapSpace A k) :=
  {φ | ∃ v : Fin k → H, (∑ i : Fin k, ‖v i‖ ^ 2 = (k : ℝ)) ∧ tupleType π v = φ}

theorem normTypeSet_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) :
    normTypeSet π k =
      {φ | ∃ v : Fin k → H, (∑ i : Fin k, ‖v i‖ ^ 2 = (k : ℝ)) ∧ tupleType π v = φ} := rfl

/-- Set $\Sigma^{\mathrm{u}}_k(\pi)$ of empirical types of orthonormal $k$-tuples in $H$. -/
def unitalTypeSet (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) : Set (CPMapSpace A k) :=
  {φ | ∃ v : Fin k → H, Orthonormal ℂ v ∧ tupleType π v = φ}

theorem unitalTypeSet_def (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (k : ℕ) :
    unitalTypeSet π k = {φ | ∃ v : Fin k → H, Orthonormal ℂ v ∧ tupleType π v = φ} := rfl

theorem isUnitalCP_of_mem_unitalTypeSet {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {k : ℕ} {φ : CPMapSpace A k}
    (hφ : φ ∈ unitalTypeSet π k) :
    IsUnitalCP φ := by
  rcases hφ with ⟨v, hv, rfl⟩
  ext i j
  rw [toMatrixFun_tupleType_one, orthonormal_iff_ite.mp hv i j, Matrix.one_apply]

/-- Equivariance of empirical types under linear combinations:
$\Phi^\pi_{(I_H \otimes Q) v} = (Q^{\mathsf{T}})^\ast \Phi^\pi_v(\cdot) Q^{\mathsf{T}}$. -/
theorem tupleType_linearComb (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) {k l : ℕ}
    (Q : Matrix (Fin l) (Fin k) ℂ) (v : Fin k → H) :
    tupleType π (tupleLinearComb Q v) = matrixCongrCP Q (tupleType π v) := by
  ext a i j
  simp only [toMatrixFun_tupleType_apply, tupleLinearComb, toMatrixFun_matrixCongrCP_apply]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply]
  ring

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- Uniform neighbourhood pullback under linear combinations: for every
$\varphi \in \mathcal{B}(A, M_k)_+$, $Q \in M_{\ell, k}(\mathbb{C})$, and neighbourhood $O$ of
$(Q^{\mathsf{T}})^\ast \varphi(\cdot) Q^{\mathsf{T}}$, there exists a neighbourhood $U$ of $\varphi$
such that $(I_K \otimes Q)[\mathcal{X}(\pi, U)] \subseteq \mathcal{X}(\pi, O)$ for every complex
Hilbert space $K$ and every unital $\star$-representation $\pi : A \to \mathcal{B}(K)$. -/
theorem exists_nhds_image_typicalTuples_subset {k l : ℕ} (Q : Matrix (Fin l) (Fin k) ℂ)
    (φ : CPMapSpace A k) {O : Set (CPMapSpace A l)} (hO : O ∈ 𝓝 (matrixCongrCP Q φ)) :
    ∃ U ∈ 𝓝 φ, ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (π : A →⋆ₐ[ℂ] (K →L[ℂ] K)),
      tupleLinearComb Q '' typicalTuples π U ⊆ typicalTuples π O := by
  refine ⟨matrixCongrCP Q ⁻¹' O, (continuous_matrixCongrCP Q).continuousAt.preimage_mem_nhds hO,
    ?_⟩
  rintro K _ _ _ π _ ⟨v, hv, rfl⟩
  change tupleType π (tupleLinearComb Q v) ∈ O
  rw [tupleType_linearComb]
  exact hv

end EmpiricalTypes

/-! ### Microstate Lebesgue volume and deterministic / annealed / zeroth-order AP entropies -/

section Entropy

/-- Coordinate measurable equivalence $(\mathbb{C}^d)^k \simeq \bigl(\mathrm{EuclideanSpace}\,
\mathbb{C}\,(\mathrm{Fin}\,d)\bigr)^k$. -/
def complexCoordEquiv (d k : ℕ) :
    (Fin k → Fin d → ℂ) ≃ᵐ (Fin k → EuclideanSpace ℂ (Fin d)) :=
  MeasurableEquiv.piCongrRight (fun _ ↦ MeasurableEquiv.toLp 2 (Fin d → ℂ))

/-- $2 k d$-dimensional Lebesgue measure $\mathrm{vol}_{2 k d}$ on
$\bigl(\mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,d)\bigr)^k$. -/
def microstateVol (d k : ℕ) : Measure (Fin k → EuclideanSpace ℂ (Fin d)) :=
  Measure.map (complexCoordEquiv d k) volume

theorem microstateVol_def (d k : ℕ) :
    microstateVol d k = Measure.map (complexCoordEquiv d k) volume := rfl

theorem microstateVol_apply (d k : ℕ) (S : Set (Fin k → EuclideanSpace ℂ (Fin d))) :
    microstateVol d k S = volume (complexCoordEquiv d k ⁻¹' S) :=
  (complexCoordEquiv d k).map_apply S

/-- Normalized microstate volume $\mathrm{vol}_{2 k d}(S) / v(d)^k \in [0, +\infty]$. -/
def normalizedMicrostateVol (d k : ℕ) (S : Set (Fin k → EuclideanSpace ℂ (Fin d))) : ℝ≥0∞ :=
  microstateVol d k S / ENNReal.ofReal (Matrix.complexUnitBallVol d ^ k)

theorem normalizedMicrostateVol_mono (d k : ℕ) :
    Monotone (normalizedMicrostateVol d k) := by
  intro S₁ S₂ hS
  exact ENNReal.div_le_div_right (measure_mono hS) _

/-- Scaled extended-real logarithm $d^{-1} \log r \in [-\infty, +\infty]$ for $d \in \mathbb{N}$
and $r \in [0, +\infty]$. -/
def scaledLog (d : ℕ) (r : ℝ≥0∞) : EReal :=
  (((d : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log r

theorem scaledLog_def (d : ℕ) (r : ℝ≥0∞) :
    scaledLog d r = (((d : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log r := rfl

theorem scaledLog_mono (d : ℕ) : Monotone (scaledLog d) := by
  intro r₁ r₂ hr
  exact mul_le_mul_of_nonneg_left (ENNReal.log_monotone hr)
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg d)))

theorem scaledLog_nonpos_of_le_one (d : ℕ) {r : ℝ≥0∞} (hr : r ≤ 1) :
    scaledLog d r ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos
    (EReal.coe_nonneg.mpr (inv_nonneg.mpr (Nat.cast_nonneg d)))
    (ENNReal.log_le_zero_iff.mpr hr)

/-- Almost periodic sequence $\boldsymbol{\pi} = (\pi_n)_{n \ge 0}$ of unital
$\star$-representations of $A$ on $\mathbb{C}^{d_n}$ with $d_n \to \infty$. -/
structure APSequence (A : Type*) [CStarAlgebra A] where
  /-- Representation dimension $d_n$ at index $n$. -/
  dim : ℕ → ℕ
  /-- Unital $\star$-representation $\pi_n : A \to \mathcal{B}(\mathbb{C}^{d_n})$ at index $n$. -/
  rep : ∀ n : ℕ, A →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin (dim n)) →L[ℂ] EuclideanSpace ℂ (Fin (dim n)))
  /-- Divergence $d_n \to \infty$ as $n \to \infty$. -/
  tendsto_dim : Tendsto dim atTop atTop

/-- Random almost periodic sequence $\boldsymbol{\pi} = (\pi_n(\omega))_{n \ge 0}$ of unital
$\star$-representations of $A$ on $\mathbb{C}^{d_n}$ on a measurable space $(\Omega, \mathcal{F})$
with $d_n \to \infty$. -/
structure RandomAPSequence (A : Type*) [CStarAlgebra A] (Ω : Type*) [MeasurableSpace Ω] where
  /-- Representation dimension $d_n$ at index $n$. -/
  dim : ℕ → ℕ
  /-- Sample-dependent unital $\star$-representation $\pi_n(\omega)$ on $\mathbb{C}^{d_n}$. -/
  rep : ∀ n : ℕ, Ω →
    A →⋆ₐ[ℂ] (EuclideanSpace ℂ (Fin (dim n)) →L[ℂ] EuclideanSpace ℂ (Fin (dim n)))
  /-- Divergence $d_n \to \infty$ as $n \to \infty$. -/
  tendsto_dim : Tendsto dim atTop atTop

/-- Constant embedding of a deterministic `APSequence` into `RandomAPSequence`. -/
def APSequence.toRandom {A : Type*} [CStarAlgebra A] (πs : APSequence A) (Ω : Type*)
    [MeasurableSpace Ω] : RandomAPSequence A Ω where
  dim := πs.dim
  rep := fun n _ ↦ πs.rep n
  tendsto_dim := πs.tendsto_dim

section EntropyDefs

variable {A Ω : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [MeasurableSpace Ω]

/-- Deterministic almost periodic entropy $\mathrm{h}_{\boldsymbol{\pi}}(\varphi) \in
[-\infty, +\infty]$. -/
def apEntropy (πs : APSequence A) {k : ℕ} (φ : CPMapSpace A k) : EReal :=
  ⨅ O ∈ 𝓝 φ, Filter.limsup
    (fun n ↦ scaledLog (πs.dim n)
      (normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n) O))) atTop

theorem apEntropy_def (πs : APSequence A) {k : ℕ} (φ : CPMapSpace A k) :
    apEntropy πs φ =
      ⨅ O ∈ 𝓝 φ, Filter.limsup
        (fun n ↦ scaledLog (πs.dim n)
          (normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n) O))) atTop := rfl

/-- Annealed almost periodic entropy $\mathrm{h}^{\mathrm{ann}}_{\boldsymbol{\pi}}(\varphi) \in
[-\infty, +\infty]$. -/
def annealedAPEntropy (πs : RandomAPSequence A Ω) (ℙ : Measure Ω) {k : ℕ}
    (φ : CPMapSpace A k) : EReal :=
  ⨅ O ∈ 𝓝 φ, Filter.limsup
    (fun n ↦ scaledLog (πs.dim n)
      (∫⁻ ω, normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n ω) O) ∂ℙ)) atTop

theorem annealedAPEntropy_def (πs : RandomAPSequence A Ω) (ℙ : Measure Ω) {k : ℕ}
    (φ : CPMapSpace A k) :
    annealedAPEntropy πs ℙ φ =
      ⨅ O ∈ 𝓝 φ, Filter.limsup
        (fun n ↦ scaledLog (πs.dim n)
          (∫⁻ ω, normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n ω) O) ∂ℙ))
        atTop := rfl

/-- Zeroth-order almost periodic entropy $\mathrm{h}^0_{\boldsymbol{\pi}}(\varphi) \in
[-\infty, +\infty]$. -/
def zerothAPEntropy (πs : RandomAPSequence A Ω) (ℙ : Measure Ω) {k : ℕ}
    (φ : CPMapSpace A k) : EReal :=
  ⨅ O ∈ 𝓝 φ, Filter.limsup
    (fun n ↦ scaledLog (πs.dim n)
      (ℙ {ω : Ω | (typicalTuples (πs.rep n ω) O).Nonempty})) atTop

theorem zerothAPEntropy_def (πs : RandomAPSequence A Ω) (ℙ : Measure Ω) {k : ℕ}
    (φ : CPMapSpace A k) :
    zerothAPEntropy πs ℙ φ =
      ⨅ O ∈ 𝓝 φ, Filter.limsup
        (fun n ↦ scaledLog (πs.dim n)
          (ℙ {ω : Ω | (typicalTuples (πs.rep n ω) O).Nonempty})) atTop := rfl

/-- Open-cover infimum reformulation of `apEntropy`. -/
theorem apEntropy_eq_coverInf (πs : APSequence A) {k : ℕ} (φ : CPMapSpace A k) :
    apEntropy πs φ =
      coverInf {U : Set (CPMapSpace A k) | IsOpen U}
        (fun U ↦ Filter.limsup
          (fun n ↦ scaledLog (πs.dim n)
            (normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n) U))) atTop) φ := by
  apply iInf_nhds_eq_coverInf_isOpen
  intro O₁ O₂ hO
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
  exact scaledLog_mono _ (normalizedMicrostateVol_mono _ _ (typicalTuples_mono _ hO))

/-- Open-cover infimum reformulation of `annealedAPEntropy`. -/
theorem annealedAPEntropy_eq_coverInf (πs : RandomAPSequence A Ω) (ℙ : Measure Ω) {k : ℕ}
    (φ : CPMapSpace A k) :
    annealedAPEntropy πs ℙ φ =
      coverInf {U : Set (CPMapSpace A k) | IsOpen U}
        (fun U ↦ Filter.limsup
          (fun n ↦ scaledLog (πs.dim n)
            (∫⁻ ω, normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n ω) U) ∂ℙ))
          atTop) φ := by
  apply iInf_nhds_eq_coverInf_isOpen
  intro O₁ O₂ hO
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
  refine scaledLog_mono _ (lintegral_mono fun ω ↦ ?_)
  exact normalizedMicrostateVol_mono _ _ (typicalTuples_mono _ hO)

/-- Open-cover infimum reformulation of `zerothAPEntropy`. -/
theorem zerothAPEntropy_eq_coverInf (πs : RandomAPSequence A Ω) (ℙ : Measure Ω) {k : ℕ}
    (φ : CPMapSpace A k) :
    zerothAPEntropy πs ℙ φ =
      coverInf {U : Set (CPMapSpace A k) | IsOpen U}
        (fun U ↦ Filter.limsup
          (fun n ↦ scaledLog (πs.dim n)
            (ℙ {ω : Ω | (typicalTuples (πs.rep n ω) U).Nonempty})) atTop) φ := by
  apply iInf_nhds_eq_coverInf_isOpen
  intro O₁ O₂ hO
  refine Filter.limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
  refine scaledLog_mono _ (measure_mono fun ω hω ↦ ?_)
  exact hω.mono (typicalTuples_mono _ hO)

/-- Convergence of a random almost periodic sequence in the large-deviations sense at rank $k$. -/
def RandomAPConvergesLD (πs : RandomAPSequence A Ω) (ℙ : Measure Ω) (k : ℕ) : Prop :=
  ConvergesInLDSense {O : Set (CPMapSpace A k) | IsOpen O}
    (fun n O ↦ scaledLog (πs.dim n) (ℙ {ω : Ω | (typicalTuples (πs.rep n ω) O).Nonempty}))
    (zerothAPEntropy πs ℙ (k := k))

/-- Upper semicontinuity of deterministic almost periodic entropy
$\mathrm{h}_{\boldsymbol{\pi}}$. -/
theorem upperSemicontinuous_apEntropy (πs : APSequence A) (k : ℕ) :
    UpperSemicontinuous (apEntropy πs (k := k)) := by
  have heq : apEntropy πs (k := k) =
      coverInf {U : Set (CPMapSpace A k) | IsOpen U}
        (fun U ↦ Filter.limsup
          (fun n ↦ scaledLog (πs.dim n)
            (normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n) U))) atTop) :=
    funext (apEntropy_eq_coverInf πs)
  rw [heq]
  exact upperSemicontinuous_coverInf (fun _ hU ↦ hU) _

/-- Upper semicontinuity of annealed almost periodic entropy
$\mathrm{h}^{\mathrm{ann}}_{\boldsymbol{\pi}}$. -/
theorem upperSemicontinuous_annealedAPEntropy (πs : RandomAPSequence A Ω) (ℙ : Measure Ω)
    (k : ℕ) :
    UpperSemicontinuous (annealedAPEntropy πs ℙ (k := k)) := by
  have heq : annealedAPEntropy πs ℙ (k := k) =
      coverInf {U : Set (CPMapSpace A k) | IsOpen U}
        (fun U ↦ Filter.limsup
          (fun n ↦ scaledLog (πs.dim n)
            (∫⁻ ω, normalizedMicrostateVol (πs.dim n) k (typicalTuples (πs.rep n ω) U) ∂ℙ))
          atTop) :=
    funext (annealedAPEntropy_eq_coverInf πs ℙ)
  rw [heq]
  exact upperSemicontinuous_coverInf (fun _ hU ↦ hU) _

/-- Upper semicontinuity of zeroth-order almost periodic entropy
$\mathrm{h}^0_{\boldsymbol{\pi}}$. -/
theorem upperSemicontinuous_zerothAPEntropy (πs : RandomAPSequence A Ω) (ℙ : Measure Ω)
    (k : ℕ) :
    UpperSemicontinuous (zerothAPEntropy πs ℙ (k := k)) := by
  have heq : zerothAPEntropy πs ℙ (k := k) =
      coverInf {U : Set (CPMapSpace A k) | IsOpen U}
        (fun U ↦ Filter.limsup
          (fun n ↦ scaledLog (πs.dim n)
            (ℙ {ω : Ω | (typicalTuples (πs.rep n ω) U).Nonempty})) atTop) :=
    funext (zerothAPEntropy_eq_coverInf πs ℙ)
  rw [heq]
  exact upperSemicontinuous_coverInf (fun _ hU ↦ hU) _

/-- Non-positivity $\mathrm{h}^0_{\boldsymbol{\pi}}(\varphi) \le 0$ of zeroth-order almost periodic
entropy on any probability space. -/
theorem zerothAPEntropy_le_zero (πs : RandomAPSequence A Ω) (ℙ : Measure Ω)
    [IsProbabilityMeasure ℙ] {k : ℕ} (φ : CPMapSpace A k) :
    zerothAPEntropy πs ℙ φ ≤ 0 := by
  have huniv : (Set.univ : Set (CPMapSpace A k)) ∈ 𝓝 φ := Filter.univ_mem
  refine (iInf₂_le Set.univ huniv).trans ?_
  refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  exact scaledLog_nonpos_of_le_one (πs.dim n) prob_le_one

/-- Deterministic specialization: for a constant random sequence $\pi_n(\omega) = \pi_n$ on a
probability space, $\mathrm{h}^{\mathrm{ann}}_{\boldsymbol{\pi}}(\varphi) =
\mathrm{h}_{\boldsymbol{\pi}}(\varphi)$. -/
theorem annealedAPEntropy_const (πs : APSequence A) (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    {k : ℕ} (φ : CPMapSpace A k) :
    annealedAPEntropy (πs.toRandom Ω) ℙ φ = apEntropy πs φ := by
  unfold annealedAPEntropy apEntropy APSequence.toRandom
  simp only [lintegral_const, measure_univ, mul_one]

end EntropyDefs

end Entropy

end AlmostPeriodicEntropy
