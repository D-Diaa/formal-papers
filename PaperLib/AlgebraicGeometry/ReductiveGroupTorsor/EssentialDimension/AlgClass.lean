module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.CohomologicalInvariant.Basic
public import PaperLib.FieldTheory.Galois.PClosedField
public import Mathlib.Data.ENat.Lattice
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.CentralSimple.Degree
public import TauCeti.Algebra.CentralSimple.Quaternion

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.Algebra.BrauerGroup.Quaternion
import TauCeti.Algebra.BrauerGroup.Splitting
import TauCeti.Algebra.Quaternion.BrauerClass

/-!
# Essential Dimension of Pointed Field Functors and Central Simple Algebra Classes

Develops the canonical functorial essential dimension and essential $p$-dimension for arbitrary
`AlgebraicGeometry.PointedFieldFunctor`s over a field $F$ (covering descent, pushforward
monotonicity along `TorsorFunctorMorphism`, base-field monotonicity, and Merkurjev's $p$-surjective
comparison theorem), and specializes to the pointed functor `AlgebraicGeometry.algClassFunctor`
of isomorphism classes of central simple algebras of degree $d$ and exponent dividing $e$.

## Main declarations

- `AlgebraicGeometry.PointedFieldFunctor.DescendsTo`,
  `AlgebraicGeometry.PointedFieldFunctor.essentialDim`,
  `AlgebraicGeometry.PointedFieldFunctor.elemEssentialDimAt`,
  `AlgebraicGeometry.PointedFieldFunctor.supEssentialDim`,
  `AlgebraicGeometry.PointedFieldFunctor.supEssentialDimAt`:
  functorial descent, essential dimension, and essential $p$-dimension of pointed field functors.
- `AlgebraicGeometry.PointedFieldFunctor.essentialDim_le_of_map`,
  `AlgebraicGeometry.PointedFieldFunctor.essentialDim_pushforward_le`,
  `AlgebraicGeometry.PointedFieldFunctor.supEssentialDim_le_of_surjective`,
  `AlgebraicGeometry.PointedFieldFunctor.supEssentialDimAt_le_of_pSurjective`,
  `AlgebraicGeometry.PointedFieldFunctor.supEssentialDimAt_le_supEssentialDim`:
  pushforward, surjectivity, and $p$-surjectivity bounds.
- `AlgebraicGeometry.IsAlgClass`, `AlgebraicGeometry.AlgClass`,
  `AlgebraicGeometry.algClassFunctor`,
  `AlgebraicGeometry.algClassFunctor_supEssentialDim_baseChange_le`,
  `AlgebraicGeometry.algClassFunctor_supEssentialDimAt_baseChange_le`,
  `AlgebraicGeometry.algClassFunctor_triv_of_isAlgClosed`,
  `AlgebraicGeometry.realQuaternion_ne_triv_algClassFunctor`:
  central simple algebra functor $\mathrm{Alg}(d, e)$ and nontriviality witnesses.

## Source correspondence

- A. S. Merkurjev (2013), *Essential dimension: a survey*, Transform. Groups 18(2), 415–481,
  Proposition 2.3 and Section 2.
- M.-A. Knus, A. Merkurjev, M. Rost, and J.-P. Tignol (1998), *The book of involutions*,
  Amer. Math. Soc. Colloq. Publ. 44, §29.
-/

@[expose] public section

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin TensorProduct Cardinal
  _root_.Quaternion
open TauCeti

universe u v w

namespace AlgebraicGeometry

/-! ### 1. Functorial Essential Dimension of Pointed Field Functors -/

namespace PointedFieldFunctor

section EssentialDim

variable {F : Type u} [Field F] (ℋ : PointedFieldFunctor.{u, v} F)

/-- A class `x : ℋ.obj K` **descends to** an intermediate field `K₀ : IntermediateField F K`
if it lies in the image of `ℋ.map K₀.val : ℋ.obj K₀ → ℋ.obj K`. -/
def DescendsTo {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K)
    (K₀ : IntermediateField F K) : Prop :=
  ∃ x₀ : ℋ.obj K₀, ℋ.map K₀.val x₀ = x

/-- Definitional unfolding of `PointedFieldFunctor.DescendsTo`. -/
theorem descendsTo_def {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K)
    (K₀ : IntermediateField F K) :
    ℋ.DescendsTo x K₀ = ∃ x₀ : ℋ.obj K₀, ℋ.map K₀.val x₀ = x := rfl

/-- Characterization of `PointedFieldFunctor.DescendsTo`. -/
@[simp, grind =]
theorem descendsTo_iff {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K)
    (K₀ : IntermediateField F K) :
    ℋ.DescendsTo x K₀ ↔ ∃ x₀ : ℋ.obj K₀, ℋ.map K₀.val x₀ = x := Iff.rfl

/-- Every class over `K` descends to `⊤ : IntermediateField F K`. -/
theorem descendsTo_top {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K) :
    ℋ.DescendsTo x ⊤ := by
  refine ⟨ℋ.map IntermediateField.topEquiv.symm.toAlgHom x, ?_⟩
  rw [← ℋ.map_comp]
  have hcomp :
      (⊤ : IntermediateField F K).val.comp
          (IntermediateField.topEquiv (F := F) (E := K)).symm.toAlgHom =
        AlgHom.id F K :=
    AlgHom.ext fun _ ↦ rfl
  rw [hcomp, ℋ.map_id]

/-- The distinguished trivial class descends to `⊥ : IntermediateField F K`. -/
theorem triv_descendsTo_bot (K : Type u) [Field K] [Algebra F K] :
    ℋ.DescendsTo (ℋ.triv K) ⊥ :=
  ⟨ℋ.triv (⊥ : IntermediateField F K), ℋ.map_triv _⟩

/-- The **essential dimension** $\mathrm{ed}_F(x) \in \mathbb{N}\cup\{\infty\}$ of an element
`x : ℋ.obj K` for a pointed field functor `ℋ`. -/
noncomputable def essentialDim {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ K₀ : IntermediateField F K,
    ℋ.DescendsTo x K₀ ∧ (Algebra.trdeg F K₀).toENat = d}

/-- Definitional unfolding of `PointedFieldFunctor.essentialDim`. -/
theorem essentialDim_def {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K) :
    ℋ.essentialDim x = sInf {d : ℕ∞ | ∃ K₀ : IntermediateField F K,
      ℋ.DescendsTo x K₀ ∧ (Algebra.trdeg F K₀).toENat = d} := rfl

/-- The infimum defining `PointedFieldFunctor.essentialDim` is attained by some subfield `K₀`. -/
theorem exists_descendsTo_essentialDim {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K) :
    ∃ K₀ : IntermediateField F K,
      ℋ.DescendsTo x K₀ ∧ (Algebra.trdeg F K₀).toENat = ℋ.essentialDim x :=
  csInf_mem (s := {d : ℕ∞ | ∃ K₀ : IntermediateField F K,
      ℋ.DescendsTo x K₀ ∧ (Algebra.trdeg F K₀).toENat = d})
    ⟨(Algebra.trdeg F (⊤ : IntermediateField F K)).toENat, ⊤, ℋ.descendsTo_top x, rfl⟩

/-- If `x` descends to `K₀`, then `ℋ.essentialDim x ≤ (Algebra.trdeg F K₀).toENat`. -/
theorem essentialDim_le_of_descendsTo {K : Type u} [Field K] [Algebra F K] {x : ℋ.obj K}
    {K₀ : IntermediateField F K} (h : ℋ.DescendsTo x K₀) :
    ℋ.essentialDim x ≤ (Algebra.trdeg F K₀).toENat :=
  sInf_le ⟨K₀, h, rfl⟩

/-- The essential dimension of `x : ℋ.obj K` is at most `(Algebra.trdeg F K).toENat`. -/
theorem essentialDim_le_trdeg {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K) :
    ℋ.essentialDim x ≤ (Algebra.trdeg F K).toENat := by
  simpa only [AlgEquiv.trdeg_eq (IntermediateField.topEquiv (F := F) (E := K))] using
    ℋ.essentialDim_le_of_descendsTo (ℋ.descendsTo_top x)

/-- Upper-bound characterization of `PointedFieldFunctor.essentialDim`. -/
theorem essentialDim_le_iff {K : Type u} [Field K] [Algebra F K] {x : ℋ.obj K} {d : ℕ∞} :
    ℋ.essentialDim x ≤ d ↔
      ∃ K₀ : IntermediateField F K, ℋ.DescendsTo x K₀ ∧ (Algebra.trdeg F K₀).toENat ≤ d :=
  ⟨fun h ↦ let ⟨K₀, hd, ht⟩ := ℋ.exists_descendsTo_essentialDim x; ⟨K₀, hd, ht.le.trans h⟩,
   fun ⟨_, hd, hle⟩ ↦ (ℋ.essentialDim_le_of_descendsTo hd).trans hle⟩

/-- Lower-bound characterization of `PointedFieldFunctor.essentialDim`. -/
theorem le_essentialDim_iff {K : Type u} [Field K] [Algebra F K] {x : ℋ.obj K} {d : ℕ∞} :
    d ≤ ℋ.essentialDim x ↔
      ∀ K₀ : IntermediateField F K, ℋ.DescendsTo x K₀ → d ≤ (Algebra.trdeg F K₀).toENat := by
  rw [essentialDim_def, le_sInf_iff]
  exact ⟨fun h K₀ hd ↦ h _ ⟨K₀, hd, rfl⟩, fun h _ ⟨K₀, hd, ht⟩ ↦ ht ▸ h K₀ hd⟩

/-- The distinguished trivial class has essential dimension `0`. -/
@[simp, grind =]
theorem essentialDim_triv (K : Type u) [Field K] [Algebra F K] :
    ℋ.essentialDim (ℋ.triv K) = 0 := by
  rw [← nonpos_iff_eq_zero]
  calc ℋ.essentialDim (ℋ.triv K)
      ≤ (Algebra.trdeg F (⊥ : IntermediateField F K)).toENat :=
        ℋ.essentialDim_le_of_descendsTo (ℋ.triv_descendsTo_bot K)
    _ = 0 := by
        rw [AlgEquiv.trdeg_eq (IntermediateField.botEquiv F K), trdeg_eq_zero, map_zero]

/-- Essential dimension does not increase under scalar extension `σ : K →ₐ[F] L`. -/
theorem essentialDim_le_of_map {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (x : ℋ.obj K) :
    ℋ.essentialDim (ℋ.map σ x) ≤ ℋ.essentialDim x := by
  obtain ⟨K₀, ⟨x₀, rfl⟩, htr⟩ := ℋ.exists_descendsTo_essentialDim x
  let K₁ : IntermediateField F L := K₀.map σ
  let e : K₀ ≃ₐ[F] K₁ := K₀.equivMap σ
  have hdesc₁ : ℋ.DescendsTo (ℋ.map σ (ℋ.map K₀.val x₀)) K₁ := by
    refine ⟨ℋ.map e.toAlgHom x₀, ?_⟩
    rw [← ℋ.map_comp, ← ℋ.map_comp]
    have hcomp : K₁.val.comp e.toAlgHom = σ.comp K₀.val := AlgHom.ext fun _ ↦ rfl
    rw [hcomp]
  calc ℋ.essentialDim (ℋ.map σ (ℋ.map K₀.val x₀))
      ≤ (Algebra.trdeg F K₁).toENat := ℋ.essentialDim_le_of_descendsTo hdesc₁
    _ = (Algebra.trdeg F K₀).toENat := by rw [AlgEquiv.trdeg_eq e]
    _ = ℋ.essentialDim (ℋ.map K₀.val x₀) := htr

/-- Essential dimension is preserved by $F$-algebra isomorphisms of the base field. -/
theorem essentialDim_map_eq_of_algEquiv {K L : Type u} [Field K] [Algebra F K]
    [Field L] [Algebra F L] (e : K ≃ₐ[F] L) (x : ℋ.obj K) :
    ℋ.essentialDim (ℋ.map e.toAlgHom x) = ℋ.essentialDim x := by
  refine le_antisymm (ℋ.essentialDim_le_of_map e.toAlgHom x) ?_
  have hback := ℋ.essentialDim_le_of_map e.symm.toAlgHom (ℋ.map e.toAlgHom x)
  rwa [← ℋ.map_comp, AlgEquiv.symm_comp, ℋ.map_id] at hback

/-- Pushforward along a `TorsorFunctorMorphism` does not increase essential dimension. -/
theorem essentialDim_pushforward_le {ℋ₁ ℋ₂ : PointedFieldFunctor.{u, v} F}
    (φ : TorsorFunctorMorphism ℋ₁ ℋ₂) {K : Type u} [Field K] [Algebra F K] (x : ℋ₁.obj K) :
    ℋ₂.essentialDim (φ.app K x) ≤ ℋ₁.essentialDim x := by
  obtain ⟨K₀, ⟨x₀, rfl⟩, htr⟩ := ℋ₁.exists_descendsTo_essentialDim x
  refine (ℋ₂.essentialDim_le_of_descendsTo ⟨φ.app K₀ x₀, ?_⟩).trans htr.le
  exact (φ.naturality K₀.val x₀).symm

/-- The **essential $p$-dimension** $\mathrm{ed}_p^{\mathcal{H}}(x)$ of a class `x : ℋ.obj K`
is the infimum of $\mathrm{ed}(x_{K'})$ over all finite extensions $K'/K$ of degree prime to $p$.
-/
noncomputable def elemEssentialDimAt (p : ℕ) {K : Type u} [Field K] [Algebra F K]
    (x : ℋ.obj K) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ (K' : Type u) (_ : Field K') (_ : Algebra F K') (_ : Algebra K K')
    (_ : IsScalarTower F K K'), FiniteDimensional K K' ∧ ¬ p ∣ Module.finrank K K' ∧
      ℋ.essentialDim (ℋ.map (IsScalarTower.toAlgHom F K K') x) = d}

/-- Definitional unfolding of `PointedFieldFunctor.elemEssentialDimAt`. -/
theorem elemEssentialDimAt_def (p : ℕ) {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K) :
    ℋ.elemEssentialDimAt p x = sInf {d : ℕ∞ | ∃ (K' : Type u) (_ : Field K') (_ : Algebra F K')
      (_ : Algebra K K') (_ : IsScalarTower F K K'), FiniteDimensional K K' ∧
        ¬ p ∣ Module.finrank K K' ∧
        ℋ.essentialDim (ℋ.map (IsScalarTower.toAlgHom F K K') x) = d} := rfl

/-- For `1 < p` (in particular any prime `p`), `elemEssentialDimAt` is at most `essentialDim`. -/
theorem elemEssentialDimAt_le_essentialDim {p : ℕ} (hp : ¬ p ∣ 1) {K : Type u} [Field K]
    [Algebra F K] (x : ℋ.obj K) :
    ℋ.elemEssentialDimAt p x ≤ ℋ.essentialDim x := by
  refine sInf_le ⟨K, inferInstance, inferInstance, Algebra.id K,
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl), inferInstance, ?_, ?_⟩
  · simpa [Module.finrank_self] using hp
  · have hid : IsScalarTower.toAlgHom F K K = AlgHom.id F K := AlgHom.ext fun _ ↦ rfl
    rw [hid, ℋ.map_id]

/-- Upper-bound characterization of `elemEssentialDimAt` along a finite prime-to-$p$ extension. -/
theorem elemEssentialDimAt_le_of_primeToP {p : ℕ} {K K' : Type u} [Field K] [Algebra F K]
    [Field K'] [Algebra F K'] [Algebra K K'] [IsScalarTower F K K']
    (hfin : FiniteDimensional K K') (hndvd : ¬ p ∣ Module.finrank K K') (x : ℋ.obj K) :
    ℋ.elemEssentialDimAt p x ≤ ℋ.essentialDim (ℋ.map (IsScalarTower.toAlgHom F K K') x) :=
  sInf_le ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, hfin, hndvd, rfl⟩

/-- Over a $p$-closed field `K`, every finite prime-to-$p$ extension has degree `1`, so
`elemEssentialDimAt p x = essentialDim x`. -/
theorem elemEssentialDimAt_eq_essentialDim_of_isPClosed {p : ℕ} (hp : ¬ p ∣ 1)
    {K : Type u} [Field K] [Algebra F K] (hK : Field.IsPClosed p K) (x : ℋ.obj K) :
    ℋ.elemEssentialDimAt p x = ℋ.essentialDim x := by
  refine le_antisymm (ℋ.elemEssentialDimAt_le_essentialDim hp x) ?_
  rw [elemEssentialDimAt_def, le_sInf_iff]
  rintro d ⟨K', _, _, _, _, hfin, hndvd, rfl⟩
  obtain ⟨k, hk⟩ := hK.exists_finrank_eq_pow K'
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hpd : p ∣ p ^ k := dvd_pow_self p hk_ne
    exact hndvd (hk ▸ hpd)
  have hfr1 : Module.finrank K K' = 1 := by simp [hk, hk0]
  let e₀ : K ≃ₐ[K] K' := AlgEquiv.ofBijective (Algebra.ofId K K')
    (_root_.Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfr1)
  let eK : K ≃ₐ[F] K' :=
    { toRingEquiv := e₀.toRingEquiv
      commutes' := fun a ↦ (IsScalarTower.algebraMap_apply F K K' a).symm }
  exact (ℋ.essentialDim_map_eq_of_algEquiv eK x).ge

/-- Pushforward along a `TorsorFunctorMorphism` does not increase `elemEssentialDimAt`. -/
theorem elemEssentialDimAt_pushforward_le {ℋ₁ ℋ₂ : PointedFieldFunctor.{u, v} F}
    (φ : TorsorFunctorMorphism ℋ₁ ℋ₂) (p : ℕ) {K : Type u} [Field K] [Algebra F K]
    (x : ℋ₁.obj K) :
    ℋ₂.elemEssentialDimAt p (φ.app K x) ≤ ℋ₁.elemEssentialDimAt p x := by
  rw [elemEssentialDimAt_def (ℋ := ℋ₁), le_sInf_iff]
  rintro d ⟨K', _, _, _, _, hfin, hndvd, rfl⟩
  refine (ℋ₂.elemEssentialDimAt_le_of_primeToP hfin hndvd (φ.app K x)).trans ?_
  rw [← φ.naturality (IsScalarTower.toAlgHom F K K') x]
  exact essentialDim_pushforward_le φ _

/-- The **essential dimension** $\mathrm{ed}_F(\mathcal{H})$ of a pointed field functor `ℋ`. -/
noncomputable def supEssentialDim : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K) (x : ℋ.obj K),
    ℋ.essentialDim x = d}

/-- Definitional unfolding of `PointedFieldFunctor.supEssentialDim`. -/
theorem supEssentialDim_def :
    ℋ.supEssentialDim = sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K)
      (x : ℋ.obj K), ℋ.essentialDim x = d} := rfl

/-- The **essential $p$-dimension** $\mathrm{ed}_F(\mathcal{H}; p)$ of a pointed field functor
`ℋ`, defined as the supremum of `ℋ.essentialDim x` over all $p$-closed extensions `K / F`. -/
noncomputable def supEssentialDimAt (p : ℕ) : ℕ∞ :=
  sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K), Field.IsPClosed p K ∧
    ∃ x : ℋ.obj K, ℋ.essentialDim x = d}

/-- Definitional unfolding of `PointedFieldFunctor.supEssentialDimAt`. -/
theorem supEssentialDimAt_def (p : ℕ) :
    ℋ.supEssentialDimAt p = sSup {d : ℕ∞ | ∃ (K : Type u) (_ : Field K) (_ : Algebra F K),
      Field.IsPClosed p K ∧ ∃ x : ℋ.obj K, ℋ.essentialDim x = d} := rfl

/-- Upper-bound characterization of `PointedFieldFunctor.supEssentialDim`. -/
theorem supEssentialDim_le_iff {d : ℕ∞} :
    ℋ.supEssentialDim ≤ d ↔
      ∀ (K : Type u) [Field K] [Algebra F K] (x : ℋ.obj K), ℋ.essentialDim x ≤ d := by
  rw [supEssentialDim_def, sSup_le_iff]
  exact ⟨fun h K _ _ x ↦ h _ ⟨K, inferInstance, inferInstance, x, rfl⟩,
    fun h _ ⟨K, _, _, x, hx⟩ ↦ hx ▸ h K x⟩

/-- Upper-bound characterization of `PointedFieldFunctor.supEssentialDimAt`. -/
theorem supEssentialDimAt_le_iff {p : ℕ} {d : ℕ∞} :
    ℋ.supEssentialDimAt p ≤ d ↔
      ∀ (K : Type u) [Field K] [Algebra F K], Field.IsPClosed p K →
        ∀ x : ℋ.obj K, ℋ.essentialDim x ≤ d := by
  rw [supEssentialDimAt_def, sSup_le_iff]
  exact ⟨fun h K _ _ hK x ↦ h _ ⟨K, inferInstance, inferInstance, hK, x, rfl⟩,
    fun h _ ⟨K, _, _, hK, x, hx⟩ ↦ hx ▸ h K hK x⟩

/-- Every element over `K / F` has essential dimension at most `ℋ.supEssentialDim`. -/
theorem essentialDim_le_supEssentialDim {K : Type u} [Field K] [Algebra F K] (x : ℋ.obj K) :
    ℋ.essentialDim x ≤ ℋ.supEssentialDim :=
  le_sSup ⟨K, inferInstance, inferInstance, x, rfl⟩

/-- Every element over a $p$-closed extension `K / F` has essential dimension at most
`ℋ.supEssentialDimAt p`. -/
theorem essentialDim_le_supEssentialDimAt {p : ℕ} {K : Type u} [Field K] [Algebra F K]
    (hK : Field.IsPClosed p K) (x : ℋ.obj K) :
    ℋ.essentialDim x ≤ ℋ.supEssentialDimAt p :=
  le_sSup ⟨K, inferInstance, inferInstance, hK, x, rfl⟩

/-- Essential $p$-dimension never exceeds essential dimension. -/
theorem supEssentialDimAt_le_supEssentialDim (p : ℕ) :
    ℋ.supEssentialDimAt p ≤ ℋ.supEssentialDim :=
  ℋ.supEssentialDimAt_le_iff.mpr fun _ _ _ _ x ↦ ℋ.essentialDim_le_supEssentialDim x

/-- A `TorsorFunctorMorphism` surjective on all extensions `K / F` satisfies
`ℋ₂.supEssentialDim ≤ ℋ₁.supEssentialDim`. -/
theorem supEssentialDim_le_of_surjective {ℋ₁ ℋ₂ : PointedFieldFunctor.{u, v} F}
    (φ : TorsorFunctorMorphism ℋ₁ ℋ₂)
    (hsurj : ∀ (K : Type u) [Field K] [Algebra F K], Function.Surjective (φ.app K)) :
    ℋ₂.supEssentialDim ≤ ℋ₁.supEssentialDim := by
  rw [supEssentialDim_le_iff]
  intro K _ _ y
  obtain ⟨x, rfl⟩ := hsurj K y
  exact (essentialDim_pushforward_le φ x).trans (ℋ₁.essentialDim_le_supEssentialDim x)

/-- **Merkurjev's $p$-surjective comparison principle** (Merkurjev 2013, Proposition 2.3):
if a `TorsorFunctorMorphism` `φ : ℋ₁ → ℋ₂` is surjective over every $p$-closed extension `K / F`,
then `ℋ₂.supEssentialDimAt p ≤ ℋ₁.supEssentialDimAt p`. -/
theorem supEssentialDimAt_le_of_pSurjective {ℋ₁ ℋ₂ : PointedFieldFunctor.{u, v} F}
    (φ : TorsorFunctorMorphism ℋ₁ ℋ₂) (p : ℕ)
    (hsurj : ∀ (K : Type u) [Field K] [Algebra F K],
      Field.IsPClosed p K → Function.Surjective (φ.app K)) :
    ℋ₂.supEssentialDimAt p ≤ ℋ₁.supEssentialDimAt p := by
  rw [supEssentialDimAt_le_iff]
  intro K _ _ hK y
  obtain ⟨x, rfl⟩ := hsurj K hK y
  exact (essentialDim_pushforward_le φ x).trans (ℋ₁.essentialDim_le_supEssentialDimAt hK x)

end EssentialDim

section FunctorBaseChange

/-- Restriction of a `PointedFieldFunctor` over `F` to a field extension `E / F`. -/
def restrictBase {F E : Type u} [Field F] [Field E] [Algebra F E]
    (ℋ : PointedFieldFunctor.{u, v} F) : PointedFieldFunctor.{u, v} E where
  obj K _ _ :=
    let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
    ℋ.obj K
  triv K _ _ :=
    let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
    ℋ.triv K
  map {K L} _ _ _ _ σ :=
    let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
    let _ : Algebra F L := RingHom.toAlgebra ((algebraMap E L).comp (algebraMap F E))
    let _ : IsScalarTower F E K := .of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower F E L := .of_algebraMap_eq fun _ ↦ rfl
    ℋ.map (σ.restrictScalars F)
  map_triv {K L} _ _ _ _ σ := by
    let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
    let _ : Algebra F L := RingHom.toAlgebra ((algebraMap E L).comp (algebraMap F E))
    let _ : IsScalarTower F E K := .of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower F E L := .of_algebraMap_eq fun _ ↦ rfl
    exact ℋ.map_triv (σ.restrictScalars F)
  map_id K _ _ x := by
    let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
    let _ : IsScalarTower F E K := .of_algebraMap_eq fun _ ↦ rfl
    exact ℋ.map_id K x
  map_comp {K L M} _ _ _ _ _ _ τ σ x := by
    let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
    let _ : Algebra F L := RingHom.toAlgebra ((algebraMap E L).comp (algebraMap F E))
    let _ : Algebra F M := RingHom.toAlgebra ((algebraMap E M).comp (algebraMap F E))
    let _ : IsScalarTower F E K := .of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower F E L := .of_algebraMap_eq fun _ ↦ rfl
    let _ : IsScalarTower F E M := .of_algebraMap_eq fun _ ↦ rfl
    exact ℋ.map_comp (τ.restrictScalars F) (σ.restrictScalars F) x

private lemma trdeg_adjoin_intermediateField_le {F E K : Type u} [Field F] [Field E]
    [Algebra F E] [Field K] [Algebra F K] [Algebra E K] [IsScalarTower F E K]
    (K₀ : IntermediateField F K) :
    Algebra.trdeg E (IntermediateField.adjoin E (K₀ : Set K)) ≤ Algebra.trdeg F K₀ := by
  let K₁ : IntermediateField E K := IntermediateField.adjoin E (K₀ : Set K)
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F (A := K₀)
  let ι : K₀ →ₐ[F] K₁ :=
    { toFun := fun x ↦ ⟨x.1, IntermediateField.subset_adjoin E (K₀ : Set K) x.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  have hK₀_alg : Algebra.IsAlgebraic (Algebra.adjoin F s) K₀ := by
    have h := hs.isAlgebraic; rwa [Subtype.range_coe] at h
  have hmem_alg (x : K₀) : IsAlgebraic (IntermediateField.adjoin E (ι '' s)) (ι x) := by
    let φ : Algebra.adjoin F s →+* IntermediateField.adjoin E (ι '' s) :=
      { toFun := fun a ↦ ⟨ι a.1, Algebra.adjoin_induction
          (fun y hy ↦ IntermediateField.subset_adjoin E _ ⟨y, hy, rfl⟩)
          (fun r ↦ by
            have hr : ι (algebraMap F K₀ r) = algebraMap E K₁ (algebraMap F E r) :=
              Subtype.ext (IsScalarTower.algebraMap_apply F E K r)
            rw [hr]; exact (IntermediateField.adjoin E (ι '' s)).algebraMap_mem (algebraMap F E r))
          (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
          (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact mul_mem ha hb) a.2⟩
        map_one' := Subtype.ext (map_one ι), map_mul' := fun _ _ ↦ Subtype.ext (map_mul ι _ _)
        map_zero' := Subtype.ext (map_zero ι), map_add' := fun _ _ ↦ Subtype.ext (map_add ι _ _) }
    have hφ_inj : Function.Injective φ := fun _ _ hab ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : IntermediateField.adjoin E (ι '' s) ↦ (z.1 : K))
        hab))
    obtain ⟨p, hp0, hp_eval⟩ := hK₀_alg.isAlgebraic x
    refine ⟨p.map φ, (Polynomial.map_injective φ hφ_inj).ne_iff' (Polynomial.map_zero φ) |>.mpr hp0,
      ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (algebraMap (IntermediateField.adjoin E (ι '' s)) K₁).comp φ =
        ι.toRingHom.comp (algebraMap (Algebra.adjoin F s) K₀) := RingHom.ext fun _ ↦ rfl
    rw [hcomp]
    change Polynomial.eval₂ (ι.toRingHom.comp (algebraMap (Algebra.adjoin F s) K₀))
      (ι.toRingHom x) p = 0
    rw [← Polynomial.hom_eval₂ p (algebraMap (Algebra.adjoin F s) K₀) ι.toRingHom x,
      ← Polynomial.aeval_def, hp_eval, map_zero]
  have hK₁_alg_A : Algebra.IsAlgebraic (IntermediateField.adjoin E (ι '' s)) K₁ := by
    let B : IntermediateField (IntermediateField.adjoin E (ι '' s)) K₁ :=
      IntermediateField.adjoin _ (Set.range ι)
    have htop : B = ⊤ := eq_top_iff.mpr fun y _ ↦ by
      have hK₁_le : K₁ ≤ (B.restrictScalars E).map K₁.val :=
        IntermediateField.adjoin_le_iff.mpr fun z hz ↦
          ⟨ι ⟨z, hz⟩, IntermediateField.subset_adjoin _ (Set.range ι) ⟨⟨z, hz⟩, rfl⟩, rfl⟩
      obtain ⟨w, hw, hwy⟩ := hK₁_le y.2; exact (Subtype.ext hwy : w = y) ▸ hw
    have hB : Algebra.IsAlgebraic (IntermediateField.adjoin E (ι '' s)) B :=
      IntermediateField.isAlgebraic_adjoin fun _ ⟨x, hx⟩ ↦ (hx ▸ hmem_alg x).isIntegral
    exact ⟨fun y ↦ by
      obtain ⟨p, hp0, hp⟩ := hB.isAlgebraic ⟨y, htop.symm ▸ trivial⟩
      have h1 := congrArg B.val hp; rw [← Polynomial.aeval_algHom_apply, map_zero] at h1
      exact ⟨p, hp0, h1⟩⟩
  have _ : Algebra.IsAlgebraic (Algebra.adjoin E (ι '' s)) K₁ :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin E (ι '' s)) (IntermediateField.adjoin E (ι '' s)) K₁
  calc Algebra.trdeg E K₁ ≤ #(ι '' s) := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (ι '' s)
    _ ≤ #s := Cardinal.mk_image_le
    _ = Algebra.trdeg F K₀ := hs.cardinalMk_eq_trdeg

private lemma essentialDim_restrictBase_le {F E : Type u} [Field F] [Field E] [Algebra F E]
    (ℋ : PointedFieldFunctor.{u, v} F) {K : Type u} [Field K] [Algebra E K]
    (x : (ℋ.restrictBase (E := E)).obj K) :
    (ℋ.restrictBase (E := E)).essentialDim x ≤
      (let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
       ℋ.essentialDim x) := by
  let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
  have _ : IsScalarTower F E K := .of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨K₀, ⟨x₀, hx₀⟩, htr⟩ := ℋ.exists_descendsTo_essentialDim x
  let K₁ : IntermediateField E K := IntermediateField.adjoin E (K₀ : Set K)
  let ι : K₀ →ₐ[F] K₁ :=
    { toFun := fun z ↦ ⟨z.1, IntermediateField.subset_adjoin E (K₀ : Set K) z.2⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl
      commutes' := fun z ↦ Subtype.ext (by
        change algebraMap F K z = algebraMap E K (algebraMap F E z)
        rw [← IsScalarTower.algebraMap_apply]) }
  let _ : Algebra F K₁ := RingHom.toAlgebra ((algebraMap E K₁).comp (algebraMap F E))
  let _ : IsScalarTower F E K₁ := .of_algebraMap_eq fun _ ↦ rfl
  have hcomp : (K₁.val.restrictScalars F).comp ι = K₀.val := AlgHom.ext fun _ ↦ rfl
  have hdesc₁ : (ℋ.restrictBase (E := E)).DescendsTo x K₁ := by
    refine ⟨ℋ.map ι x₀, ?_⟩
    dsimp only [PointedFieldFunctor.restrictBase]
    rw [← ℋ.map_comp, hcomp, hx₀]
  calc (ℋ.restrictBase (E := E)).essentialDim x
      ≤ (Algebra.trdeg E K₁).toENat :=
        (ℋ.restrictBase (E := E)).essentialDim_le_of_descendsTo hdesc₁
    _ ≤ (Algebra.trdeg F K₀).toENat :=
        OrderHomClass.mono Cardinal.toENat (trdeg_adjoin_intermediateField_le K₀)
    _ = ℋ.essentialDim x := htr

/-- **Base-field monotonicity of essential dimension** for any pointed field functor. -/
theorem supEssentialDim_restrictBase_le {F E : Type u} [Field F] [Field E] [Algebra F E]
    (ℋ : PointedFieldFunctor.{u, v} F) :
    (ℋ.restrictBase (E := E)).supEssentialDim ≤ ℋ.supEssentialDim := by
  rw [supEssentialDim_le_iff]
  intro K _ _ x
  let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
  exact (essentialDim_restrictBase_le ℋ x).trans (ℋ.essentialDim_le_supEssentialDim x)

/-- **Base-field monotonicity of essential $p$-dimension** for any pointed field functor. -/
theorem supEssentialDimAt_restrictBase_le {F E : Type u} [Field F] [Field E] [Algebra F E]
    (ℋ : PointedFieldFunctor.{u, v} F) (p : ℕ) :
    (ℋ.restrictBase (E := E)).supEssentialDimAt p ≤ ℋ.supEssentialDimAt p := by
  rw [supEssentialDimAt_le_iff]
  intro K _ _ hK x
  let _ : Algebra F K := RingHom.toAlgebra ((algebraMap E K).comp (algebraMap F E))
  exact (essentialDim_restrictBase_le ℋ x).trans (ℋ.essentialDim_le_supEssentialDimAt hK x)

end FunctorBaseChange

end PointedFieldFunctor

/-! ### 2. The Functor $\mathrm{Alg}(d, e)$ of Central Simple Algebras -/

section AlgClassSection

/-- A finite-dimensional central simple `K`-algebra `B` belongs to $\mathrm{Alg}(d, e)(K)$
if its degree equals `d` and its Brauer class satisfies `[B] ^ e = 1`. -/
def IsAlgClass (d e : ℕ) (K : Type u) [Field K] (B : CSA.{u, u} K) : Prop :=
  TauCeti.Algebra.deg K B = d ∧ (BrauerGroup.mk B) ^ e = 1

/-- Definitional unfolding of `AlgebraicGeometry.IsAlgClass`. -/
theorem isAlgClass_def (d e : ℕ) (K : Type u) [Field K] (B : CSA.{u, u} K) :
    IsAlgClass d e K B = (TauCeti.Algebra.deg K B = d ∧ (BrauerGroup.mk B) ^ e = 1) := rfl

/-- Characterization of `AlgebraicGeometry.IsAlgClass`. -/
@[simp, grind =]
theorem isAlgClass_iff (d e : ℕ) (K : Type u) [Field K] (B : CSA.{u, u} K) :
    IsAlgClass d e K B ↔ TauCeti.Algebra.deg K B = d ∧ (BrauerGroup.mk B) ^ e = 1 := Iff.rfl

/-- An algebra isomorphism over `K` preserves membership in `IsAlgClass d e`. -/
theorem IsAlgClass.of_algEquiv {d e : ℕ} {K : Type u} [Field K] {A B : CSA.{u, u} K}
    (hA : IsAlgClass d e K A) (iso : A ≃ₐ[K] B) : IsAlgClass d e K B := by
  refine ⟨?_, ?_⟩
  · rw [← TauCeti.Algebra.deg_eq_of_algEquiv iso, hA.1]
  · rw [← BrauerGroup.mk_eq_mk_of_algEquiv iso, hA.2]

/-- Base change preserves membership in `IsAlgClass d e`. -/
theorem IsAlgClass.baseChange {d e : ℕ} {K L : Type u} [Field K] [Field L] [Algebra K L]
    {B : CSA.{u, u} K} (hB : IsAlgClass d e K B) :
    IsAlgClass d e L (CSA.baseChange L B) := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Algebra.deg_baseChange, hB.1]
  · rw [← BrauerGroup.baseChange_mk K L B, ← map_pow, hB.2, map_one]

/-- Monotonicity of `IsAlgClass` under exponent divisibility `e₁ ∣ e₂`. -/
theorem IsAlgClass.dvd_exponent {d e₁ e₂ : ℕ} (hdvd : e₁ ∣ e₂) {K : Type u} [Field K]
    {B : CSA.{u, u} K} (hB : IsAlgClass d e₁ K B) : IsAlgClass d e₂ K B := by
  obtain ⟨k, rfl⟩ := hdvd
  exact ⟨hB.1, by rw [pow_mul, hB.2, one_pow]⟩

/-- Passing to `m × m` matrices multiplies the degree by `m` while preserving exponent `e`. -/
theorem IsAlgClass.matrix {d e m : ℕ} [NeZero m] {K : Type u} [Field K]
    {B : CSA.{u, u} K} (hB : IsAlgClass d e K B) :
    IsAlgClass (m * d) e K (CSA.matrix B m) := by
  refine ⟨?_, ?_⟩
  · rw [TauCeti.Algebra.deg_matrix, hB.1]
  · rw [BrauerGroup.mk_matrix, hB.2]

/-- The split matrix algebra $M_d(K)$ belongs to `IsAlgClass d e K` for any `d ≠ 0`. -/
theorem matrix_base_isAlgClass (d e : ℕ) [NeZero d] (K : Type u) [Field K] :
    IsAlgClass d e K (CSA.matrix (CSA.base K) d) := by
  simp

/-- Setoid of `K`-algebra isomorphism on central simple algebras of degree `d` and exponent `∣ e`.
-/
def AlgClass.setoid (d e : ℕ) (K : Type u) [Field K] :
    Setoid {B : CSA.{u, u} K // IsAlgClass d e K B} where
  r A B := Nonempty (A.1 ≃ₐ[K] B.1)
  iseqv :=
    ⟨fun _ ↦ ⟨AlgEquiv.refl⟩,
     fun ⟨f⟩ ↦ ⟨f.symm⟩,
     fun ⟨f⟩ ⟨g⟩ ↦ ⟨f.trans g⟩⟩

/-- Isomorphism classes of central simple `K`-algebras of degree `d` and exponent dividing `e`. -/
def AlgClass (d e : ℕ) (K : Type u) [Field K] : Type (u + 1) :=
  Quotient (AlgClass.setoid d e K)

namespace AlgClass

/-- Quotient constructor sending `B : CSA.{u, u} K` satisfying `IsAlgClass d e K B` to its
isomorphism class in `AlgClass d e K`. -/
def mk {d e : ℕ} {K : Type u} [Field K] (B : CSA.{u, u} K) (hB : IsAlgClass d e K B) :
    AlgClass d e K :=
  Quotient.mk (setoid d e K) ⟨B, hB⟩

@[simp, grind =]
theorem mk_eq_mk_iff {d e : ℕ} {K : Type u} [Field K] {A B : CSA.{u, u} K}
    {hA : IsAlgClass d e K A} {hB : IsAlgClass d e K B} :
    mk A hA = mk B hB ↔ Nonempty (A ≃ₐ[K] B) :=
  Quotient.eq

/-- Every class in `AlgClass d e K` is represented by some `B : CSA.{u, u} K`. -/
theorem exists_rep {d e : ℕ} {K : Type u} [Field K] (x : AlgClass d e K) :
    ∃ (B : CSA.{u, u} K) (hB : IsAlgClass d e K B), mk B hB = x :=
  let ⟨⟨B, hB⟩, h⟩ := Quotient.exists_rep x
  ⟨B, hB, h⟩

/-- The distinguished trivial class of the split matrix algebra $M_d(K)$. -/
noncomputable def triv (d e : ℕ) [NeZero d] (K : Type u) [Field K] : AlgClass d e K :=
  mk (CSA.matrix (CSA.base K) d) (matrix_base_isAlgClass d e K)

/-- Over an algebraically closed field `K`, `AlgClass d e K` is subsingleton
(every class is split). -/
theorem subsingleton_of_isAlgClosed (d e : ℕ) (K : Type u) [Field K]
    [IsAlgClosed K] : Subsingleton (AlgClass d e K) where
  allEq x y := by
    obtain ⟨A, hA, rfl⟩ := exists_rep x
    obtain ⟨B, hB, rfl⟩ := exists_rep y
    rw [mk_eq_mk_iff]
    obtain ⟨eA⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K K A
    obtain ⟨eB⟩ := IsSimpleRing.nonempty_algEquiv_matrix_baseChange_of_isSepClosed K K B
    have hKA : K ⊗[K] A ≃ₐ[K] A := Algebra.TensorProduct.lid K A
    have hKB : K ⊗[K] B ≃ₐ[K] B := Algebra.TensorProduct.lid K B
    have hdegA : TauCeti.Algebra.deg K A = d := hA.1
    have hdegB : TauCeti.Algebra.deg K B = d := hB.1
    rw [hdegA] at eA
    rw [hdegB] at eB
    exact ⟨(hKA.symm.trans eA).trans (eB.symm.trans hKB)⟩

/-- Scalar extension of an `AlgClass` along a field homomorphism `σ : K →ₐ[F] L`. -/
noncomputable def baseChange {F K L : Type u} [Field F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] {d e : ℕ} (σ : K →ₐ[F] L) :
    AlgClass d e K → AlgClass d e L :=
  Quotient.map
    (fun A ↦
      let _ : Algebra K L := σ.toRingHom.toAlgebra
      ⟨CSA.baseChange L A.1, A.2.baseChange⟩)
    (fun _ _ ⟨iso⟩ ↦
      let _ : Algebra K L := σ.toRingHom.toAlgebra
      ⟨Algebra.TensorProduct.congr AlgEquiv.refl iso⟩)

theorem baseChange_mk {F K L : Type u} [Field F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] {d e : ℕ} (σ : K →ₐ[F] L)
    (B : CSA.{u, u} K) (hB : IsAlgClass d e K B) :
    let _ : Algebra K L := σ.toRingHom.toAlgebra
    baseChange σ (mk B hB) = mk (CSA.baseChange L B) hB.baseChange := rfl

private lemma nonempty_algEquiv_baseChange_id {F K : Type u} [Field F] [Field K] [Algebra F K]
    (B : CSA.{u, u} K) :
    let _ : Algebra K K := (AlgHom.id F K).toRingHom.toAlgebra
    Nonempty ((CSA.baseChange K B : Type u) ≃ₐ[K] (B : Type u)) := by
  have heq : (AlgHom.id F K).toRingHom.toAlgebra = Algebra.id K :=
    Algebra.algebra_ext _ _ fun _ ↦ rfl
  change Nonempty ((@CSA.baseChange K _ K _ ((AlgHom.id F K).toRingHom.toAlgebra) B : Type u)
    ≃ₐ[K] (B : Type u))
  rw [heq]
  exact ⟨Algebra.TensorProduct.lid K (B : Type u)⟩

private noncomputable def baseChangeMatrixBaseAlgEquiv {F K L : Type u} [Field F] [Field K]
    [Algebra F K] [Field L] [Algebra F L] (σ : K →ₐ[F] L) (d : ℕ) [NeZero d] :
    let _ : Algebra K L := σ.toRingHom.toAlgebra
    (CSA.baseChange L (CSA.matrix (CSA.base K) d) : Type u) ≃ₐ[L]
      (CSA.matrix (CSA.base L) d : Type u) := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  exact (Algebra.matrixCoeffBaseChangeAlgEquiv K L (Fin d) K).trans
    (AlgEquiv.mapMatrix (Algebra.TensorProduct.rid K L L))

theorem baseChange_triv {F K L : Type u} [Field F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] (d e : ℕ) [NeZero d] (σ : K →ₐ[F] L) :
    baseChange σ (triv d e K) = triv d e L := by
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  rw [triv, triv, baseChange_mk, mk_eq_mk_iff]
  exact ⟨baseChangeMatrixBaseAlgEquiv σ d⟩

theorem baseChange_id {F K : Type u} [Field F] [Field K] [Algebra F K] {d e : ℕ}
    (x : AlgClass d e K) :
    baseChange (AlgHom.id F K) x = x := by
  obtain ⟨B, hB, rfl⟩ := exists_rep x
  rw [baseChange_mk, mk_eq_mk_iff]
  exact nonempty_algEquiv_baseChange_id B

theorem baseChange_comp {F K L M : Type u} [Field F] [Field K] [Algebra F K]
    [Field L] [Algebra F L] [Field M] [Algebra F M] {d e : ℕ}
    (τ : L →ₐ[F] M) (σ : K →ₐ[F] L) (x : AlgClass d e K) :
    baseChange (τ.comp σ) x = baseChange τ (baseChange σ x) := by
  obtain ⟨B, hB, rfl⟩ := exists_rep x
  let _ : Algebra K L := σ.toRingHom.toAlgebra
  let _ : Algebra L M := τ.toRingHom.toAlgebra
  let _ : Algebra K M := (τ.comp σ).toRingHom.toAlgebra
  have _ : IsScalarTower K L M := .of_algebraMap_eq fun _ ↦ rfl
  rw [baseChange_mk, baseChange_mk, baseChange_mk, mk_eq_mk_iff]
  exact ⟨(TauCeti.Algebra.TensorProduct.baseChangeTowerAlgEquiv K L (B : Type u) M).symm⟩

end AlgClass

/-- The pointed field functor $\mathrm{Alg}(d, e)$ sending each extension $K/F$ to the set of
isomorphism classes of central simple $K$-algebras of degree $d$ and exponent dividing $e$. -/
noncomputable def algClassFunctor (F : Type u) [Field F] (d e : ℕ) [NeZero d] :
    PointedFieldFunctor.{u, u + 1} F where
  obj K _ _ := AlgClass d e K
  triv K _ _ := AlgClass.triv d e K
  map σ := AlgClass.baseChange σ
  map_triv σ := AlgClass.baseChange_triv d e σ
  map_id _ _ _ := AlgClass.baseChange_id
  map_comp τ σ := AlgClass.baseChange_comp τ σ

/-- Definitional unfolding of `(algClassFunctor F d e).obj`. -/
@[simp, grind =]
theorem algClassFunctor_obj (F : Type u) [Field F] (d e : ℕ) [NeZero d] (K : Type u)
    [Field K] [Algebra F K] :
    (algClassFunctor F d e).obj K = AlgClass d e K := rfl

/-- Definitional unfolding of `(algClassFunctor F d e).triv`. -/
@[simp, grind =]
theorem algClassFunctor_triv (F : Type u) [Field F] (d e : ℕ) [NeZero d] (K : Type u)
    [Field K] [Algebra F K] :
    (algClassFunctor F d e).triv K = AlgClass.triv d e K := rfl

/-- Definitional unfolding of `(algClassFunctor F d e).map`. -/
@[simp, grind =]
theorem algClassFunctor_map (F : Type u) [Field F] (d e : ℕ) [NeZero d]
    {K L : Type u} [Field K] [Algebra F K] [Field L] [Algebra F L]
    (σ : K →ₐ[F] L) (x : AlgClass d e K) :
    (algClassFunctor F d e).map σ x = AlgClass.baseChange σ x := rfl

/-- Over an algebraically closed extension `K / F`, every class in `(algClassFunctor F d e).obj K`
equals the distinguished trivial class `(algClassFunctor F d e).triv K`. -/
theorem algClassFunctor_triv_of_isAlgClosed (F : Type u) [Field F] (d e : ℕ) [NeZero d]
    (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K]
    (x : (algClassFunctor F d e).obj K) :
    x = (algClassFunctor F d e).triv K :=
  @Subsingleton.elim _ (AlgClass.subsingleton_of_isAlgClosed d e K) _ _

/-- Base-field monotonicity of essential dimension for $\mathrm{Alg}(d, e)$:
`ed_E(Alg(d, e)) ≤ ed_F(Alg(d, e))` for any extension `E / F`. -/
theorem algClassFunctor_supEssentialDim_baseChange_le (F E : Type u) [Field F] [Field E]
    [Algebra F E] (d e : ℕ) [NeZero d] :
    (algClassFunctor E d e).supEssentialDim ≤ (algClassFunctor F d e).supEssentialDim := by
  have hrestrict : (algClassFunctor E d e).supEssentialDim =
      ((algClassFunctor F d e).restrictBase (E := E)).supEssentialDim := by
    simp only [PointedFieldFunctor.supEssentialDim_def, algClassFunctor_obj,
      PointedFieldFunctor.restrictBase]
    congr 1
  rw [hrestrict]
  exact PointedFieldFunctor.supEssentialDim_restrictBase_le (algClassFunctor F d e)

/-- Base-field monotonicity of essential $p$-dimension for $\mathrm{Alg}(d, e)$:
`ed_E(Alg(d, e); p) ≤ ed_F(Alg(d, e); p)` for any extension `E / F`. -/
theorem algClassFunctor_supEssentialDimAt_baseChange_le (F E : Type u) [Field F] [Field E]
    [Algebra F E] (d e p : ℕ) [NeZero d] :
    (algClassFunctor E d e).supEssentialDimAt p ≤ (algClassFunctor F d e).supEssentialDimAt p := by
  have hrestrict : (algClassFunctor E d e).supEssentialDimAt p =
      ((algClassFunctor F d e).restrictBase (E := E)).supEssentialDimAt p := by
    simp only [PointedFieldFunctor.supEssentialDimAt_def, algClassFunctor_obj,
      PointedFieldFunctor.restrictBase]
    congr 1
  rw [hrestrict]
  exact PointedFieldFunctor.supEssentialDimAt_restrictBase_le (algClassFunctor F d e) p

/-- Hamilton's quaternions `ℍ[ℝ]` give a nontrivial element of `(algClassFunctor ℝ 2 2).obj ℝ`.
-/
theorem realQuaternion_ne_triv_algClassFunctor :
    let hQ : IsAlgClass 2 2 ℝ (CSA.of ℝ ℍ[ℝ]) :=
      ⟨TauCeti.Algebra.deg_eq_of_finrank_eq_sq (n := 2) (by
          rw [_root_.Quaternion.finrank_eq_four]; norm_num),
       by
        rw [← TauCeti.Quaternion.orderOf_mk_eq_two, pow_orderOf_eq_one]⟩
    AlgClass.mk (CSA.of ℝ ℍ[ℝ]) hQ ≠ (algClassFunctor ℝ 2 2).triv ℝ := by
  intro hQ heq
  rw [algClassFunctor_triv, AlgClass.triv, AlgClass.mk_eq_mk_iff] at heq
  obtain ⟨e⟩ := heq
  have htriv : BrauerGroup.mk (CSA.of ℝ ℍ[ℝ]) = 1 :=
    (BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of ℝ ℍ[ℝ])
      (B := CSA.matrix (CSA.base ℝ) 2) e).trans
      (by simp [BrauerGroup.mk_matrix])
  exact TauCeti.Quaternion.mk_ne_one htriv

end AlgClassSection

end AlgebraicGeometry
