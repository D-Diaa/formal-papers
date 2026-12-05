module

public import PaperLib.Analysis.LocallyConvex.StereotypeSpace
public import PaperLib.CategoryTheory.MorphismProperty.Envelopes
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.UniformSpace.Compact

/-!
# Stereotype Algebras, Nilpotent Jet Extensions, and Envelope Test Classes

A topological algebra `A` over `𝕜` (`[RCLike 𝕜]`) is a **stereotype algebra**
(`Stereotype.IsStereotypeAlgebra 𝕜 A`) if its underlying topological vector space is a stereotype
space (`Stereotype.IsStereotypeSpace 𝕜 A`) and its multiplication is hypocontinuous with respect to
totally bounded subsets (`Stereotype.HasStereotypeMul A`): for every zero neighborhood `U ∈ 𝓝 0` and
every totally bounded subset `S`, there exists `V ∈ 𝓝 0` such that `V * S ⊆ U` and `S * V ⊆ U`.

We prove that every complete uniform topological ring with jointly continuous multiplication
satisfies `HasStereotypeMul` (hence so does every Banach algebra, `C⋆`-algebra, and Hausdorff
finite-dimensional algebra), that `HasStereotypeMul` implies separate continuity of multiplication
and is closed under binary and finite products, and that `Matrix n n ℂ` (for `n = Fin 2`
noncommutative) is an involutive stereotype algebra. We also construct the bundled categories
`StereotypeAlgCat 𝕜` and `InvStereotypeAlgCat 𝕜`, the multiplicative class of dense morphisms, the
truncated multi-index jet `⋆`-algebra `NilpotentJetAlgebra m B` ($B[m] = B[\tau_1,\dots,\tau_d] /
(\tau_i^{m_i+1}=0)$ with self-adjoint commuting nilpotent generators), and the continuous and smooth
test morphism properties for `C⋆`-algebra and `C⋆[m]`-algebra envelopes.

## Main declarations

* `Stereotype.HasStereotypeMul`, `Stereotype.HasStereotypeMul.of_complete_continuousMul`,
  `Stereotype.HasStereotypeMul.of_finiteDimensional`,
  `Stereotype.continuous_mul_left_of_hasStereotypeMul`,
  `Stereotype.continuous_mul_right_of_hasStereotypeMul`,
  `Stereotype.instHasStereotypeMulProd`, `Stereotype.instHasStereotypeMulPi`: totally-bounded
  hypocontinuous multiplication, automatic validity on complete topological rings and Hausdorff
  finite-dimensional algebras, separate continuity, and product permanence.
* `Stereotype.IsStereotypeAlgebra`, `Stereotype.IsInvolutiveStereotypeAlgebra`,
  `Stereotype.instIsInvolutiveStereotypeAlgebraSelf`,
  `Stereotype.instIsInvolutiveStereotypeAlgebraProd`,
  `Stereotype.instIsInvolutiveStereotypeAlgebraPi`,
  `Stereotype.instIsInvolutiveStereotypeAlgebraMatrix`,
  `Stereotype.exists_noncomm_involutiveStereotypeAlgebra`: stereotype and involutive stereotype
  algebra classes with scalar, product, finite-function, and noncommutative matrix instances.
* `Stereotype.JetMultiIndex`, `Stereotype.NilpotentJetAlgebra`,
  `Stereotype.NilpotentJetAlgebra.constantStarAlgHom`,
  `Stereotype.NilpotentJetAlgebra.augmentationStarAlgHom`,
  `Stereotype.NilpotentJetAlgebra.generator`,
  `Stereotype.NilpotentJetAlgebra.isSelfAdjoint_generator`,
  `Stereotype.NilpotentJetAlgebra.generator_comm`,
  `Stereotype.NilpotentJetAlgebra.generator_pow_succ_eq_zero`: the truncated jet `⋆`-algebra `B[m]`
  with self-adjoint central nilpotent generators.
* `Stereotype.StereotypeAlgCat`, `Stereotype.InvStereotypeAlgCat`,
  `Stereotype.StereotypeAlgCat.denseMorphisms`, `Stereotype.InvStereotypeAlgCat.denseMorphisms`,
  `Stereotype.InvStereotypeAlgCat.cstarTestMorphisms`,
  `Stereotype.InvStereotypeAlgCat.smoothJetTestMorphisms`: bundled categories, dense extension
  morphisms, and continuous (`C⋆`) / smooth (`C⋆[m]`) envelope test classes.
-/

public section

open CategoryTheory Filter Function Set Topology
open scoped Pointwise Matrix.Norms.L2Operator

universe u v w

namespace Stereotype

section StereotypeMultiplication

/-- **Stereotype (totally-bounded hypocontinuous) multiplication** on a topological additive group
`A` equipped with multiplication: for every zero neighborhood `U ∈ 𝓝 0` and every totally bounded
subset `S`, there exists a zero neighborhood `V ∈ 𝓝 0` such that `V * S ⊆ U` and `S * V ⊆ U`. -/
class HasStereotypeMul (A : Type v) [AddCommGroup A] [Mul A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] : Prop where
  /-- Existence of a two-sided zero neighborhood absorbing any totally bounded subset into `U`. -/
  exists_nhds_zero_mul :
    ∀ U ∈ 𝓝 (0 : A), ∀ S ∈ totallyBoundedSets A, ∃ V ∈ 𝓝 (0 : A), V * S ⊆ U ∧ S * V ⊆ U

/-- Unpack `HasStereotypeMul.exists_nhds_zero_mul`. -/
theorem exists_nhds_zero_mul_of_totallyBounded {A : Type v} [AddCommGroup A] [Mul A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [HasStereotypeMul A]
    {U : Set A} (hU : U ∈ 𝓝 (0 : A)) {S : Set A} (hS : S ∈ totallyBoundedSets A) :
    ∃ V ∈ 𝓝 (0 : A), V * S ⊆ U ∧ S * V ⊆ U :=
  HasStereotypeMul.exists_nhds_zero_mul U hU S hS

/-- **Complete topological ring theorem**: every complete uniform ring with jointly continuous
multiplication satisfies `HasStereotypeMul`. -/
theorem HasStereotypeMul.of_complete_continuousMul {A : Type v} [Ring A] [UniformSpace A]
    [IsUniformAddGroup A] [CompleteSpace A] [ContinuousMul A] : HasStereotypeMul A where
  exists_nhds_zero_mul U hU S hS := by
    have htb : TotallyBounded S := mem_totallyBoundedSets_iff_of_uniform.mp hS
    have hK : IsCompact (closure S) :=
      (TotallyBounded.closure htb).isCompact_of_isClosed isClosed_closure
    let W : Set (A × A) := (fun p : A × A ↦ p.1 * p.2) ⁻¹' U
    have hleft : W ∈ 𝓝 (0 : A) ×ˢ 𝓝ˢ (closure S) := by
      refine hK.mem_prod_nhdsSet_of_forall fun x _ ↦ ?_
      rw [← nhds_prod_eq]
      exact continuous_mul.continuousAt.preimage_mem_nhds (by simpa [zero_mul] using hU)
    have hright : W ∈ 𝓝ˢ (closure S) ×ˢ 𝓝 (0 : A) := by
      refine hK.mem_nhdsSet_prod_of_forall fun x _ ↦ ?_
      rw [← nhds_prod_eq]
      exact continuous_mul.continuousAt.preimage_mem_nhds (by simpa [mul_zero] using hU)
    rcases Filter.mem_prod_iff.mp hleft with ⟨V₁, hV₁, O₁, hO₁, hsub₁⟩
    rcases Filter.mem_prod_iff.mp hright with ⟨O₂, hO₂, V₂, hV₂, hsub₂⟩
    have hSO₁ : S ⊆ O₁ := subset_closure.trans (subset_of_mem_nhdsSet hO₁)
    have hSO₂ : S ⊆ O₂ := subset_closure.trans (subset_of_mem_nhdsSet hO₂)
    refine ⟨V₁ ∩ V₂, Filter.inter_mem hV₁ hV₂, ?_, ?_⟩
    · intro z hz
      rcases Set.mem_mul.mp hz with ⟨v, hv, s, hs, rfl⟩
      have hp : (v, s) ∈ V₁ ×ˢ O₁ := ⟨hv.1, hSO₁ hs⟩
      exact hsub₁ hp
    · intro z hz
      rcases Set.mem_mul.mp hz with ⟨s, hs, v, hv, rfl⟩
      have hp : (s, v) ∈ O₂ ×ˢ V₂ := ⟨hSO₂ hs, hv.2⟩
      exact hsub₂ hp

/-- **Finite-dimensional algebra theorem**: every Hausdorff finite-dimensional topological algebra
over `𝕜` (`[RCLike 𝕜]`) with continuous multiplication satisfies `HasStereotypeMul`. -/
theorem HasStereotypeMul.of_finiteDimensional (𝕜 : Type u) [RCLike 𝕜] {A : Type v} [Ring A]
    [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
    [T2Space A] [FiniteDimensional 𝕜 A] [ContinuousMul A] : HasStereotypeMul A := by
  let _ : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace A := FiniteDimensional.completeSpace 𝕜 A
  exact HasStereotypeMul.of_complete_continuousMul

/-- `HasStereotypeMul` implies continuity of left multiplication `(a * ·)` for every `a : A`. -/
theorem continuous_mul_left_of_hasStereotypeMul {A : Type v} [Ring A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [HasStereotypeMul A] (a : A) :
    Continuous (fun x : A ↦ a * x) := by
  refine continuous_of_continuousAt_zero (AddMonoidHom.mulLeft a) ?_
  change Tendsto (fun x : A ↦ a * x) (𝓝 0) (𝓝 (a * 0))
  rw [mul_zero, Filter.tendsto_def]
  intro U hU
  obtain ⟨V, hV, _, hSV⟩ :=
    HasStereotypeMul.exists_nhds_zero_mul U hU {a} (singleton_mem_totallyBoundedSets a)
  exact Filter.mem_of_superset hV fun v hv ↦
    show a * v ∈ U from hSV (Set.mul_mem_mul (Set.mem_singleton a) hv)

/-- `HasStereotypeMul` implies continuity of right multiplication `(· * a)` for every `a : A`. -/
theorem continuous_mul_right_of_hasStereotypeMul {A : Type v} [Ring A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [HasStereotypeMul A] (a : A) :
    Continuous (fun x : A ↦ x * a) := by
  refine continuous_of_continuousAt_zero (AddMonoidHom.mulRight a) ?_
  change Tendsto (fun x : A ↦ x * a) (𝓝 0) (𝓝 (0 * a))
  rw [zero_mul, Filter.tendsto_def]
  intro U hU
  obtain ⟨V, hV, hVS, _⟩ :=
    HasStereotypeMul.exists_nhds_zero_mul U hU {a} (singleton_mem_totallyBoundedSets a)
  exact Filter.mem_of_superset hV fun v hv ↦
    show v * a ∈ U from hVS (Set.mul_mem_mul hv (Set.mem_singleton a))

/-- Binary products preserve `HasStereotypeMul`. -/
instance instHasStereotypeMulProd {A : Type v} {B : Type w} [AddCommGroup A] [Mul A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [HasStereotypeMul A]
    [AddCommGroup B] [Mul B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [HasStereotypeMul B] : HasStereotypeMul (A × B) where
  exists_nhds_zero_mul U hU S hS := by
    rw [show (0 : A × B) = (0, 0) from rfl, nhds_prod_eq] at hU
    rcases Filter.mem_prod_iff.mp hU with ⟨UA, hUA, UB, hUB, hUsub⟩
    have hSA : Prod.fst '' S ∈ totallyBoundedSets A := by
      rw [totallyBoundedSets_def] at hS ⊢
      let _ : UniformSpace (A × B) := IsTopologicalAddGroup.rightUniformSpace (A × B)
      have _ : IsUniformAddGroup (A × B) := isUniformAddGroup_of_addCommGroup
      let _ : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
      have _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
      have huc : UniformContinuous (AddMonoidHom.fst A B) :=
        uniformContinuous_addMonoidHom_of_continuous continuous_fst
      exact TotallyBounded.image hS huc
    have hSB : Prod.snd '' S ∈ totallyBoundedSets B := by
      rw [totallyBoundedSets_def] at hS ⊢
      let _ : UniformSpace (A × B) := IsTopologicalAddGroup.rightUniformSpace (A × B)
      have _ : IsUniformAddGroup (A × B) := isUniformAddGroup_of_addCommGroup
      let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace B
      have _ : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
      have huc : UniformContinuous (AddMonoidHom.snd A B) :=
        uniformContinuous_addMonoidHom_of_continuous continuous_snd
      exact TotallyBounded.image hS huc
    obtain ⟨VA, hVA, hVAL, hVAR⟩ := HasStereotypeMul.exists_nhds_zero_mul UA hUA _ hSA
    obtain ⟨VB, hVB, hVBL, hVBR⟩ := HasStereotypeMul.exists_nhds_zero_mul UB hUB _ hSB
    have hVmem : VA ×ˢ VB ∈ 𝓝 (0 : A × B) := by
      rw [show (0 : A × B) = (0, 0) from rfl, nhds_prod_eq]
      exact Filter.prod_mem_prod hVA hVB
    refine ⟨VA ×ˢ VB, hVmem, ?_, ?_⟩
    · intro z hz
      rcases Set.mem_mul.mp hz with ⟨⟨va, vb⟩, ⟨hva, hvb⟩, ⟨sa, sb⟩, hs, rfl⟩
      have hp : (va * sa, vb * sb) ∈ UA ×ˢ UB :=
        ⟨hVAL (Set.mul_mem_mul hva ⟨(sa, sb), hs, rfl⟩),
          hVBL (Set.mul_mem_mul hvb ⟨(sa, sb), hs, rfl⟩)⟩
      exact hUsub hp
    · intro z hz
      rcases Set.mem_mul.mp hz with ⟨⟨sa, sb⟩, hs, ⟨va, vb⟩, ⟨hva, hvb⟩, rfl⟩
      have hp : (sa * va, sb * vb) ∈ UA ×ˢ UB :=
        ⟨hVAR (Set.mul_mem_mul ⟨(sa, sb), hs, rfl⟩ hva),
          hVBR (Set.mul_mem_mul ⟨(sa, sb), hs, rfl⟩ hvb)⟩
      exact hUsub hp

/-- Finite products preserve `HasStereotypeMul`. -/
instance instHasStereotypeMulPi {ι : Type*} [Finite ι] {A : ι → Type v}
    [∀ i, AddCommGroup (A i)] [∀ i, Mul (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalAddGroup (A i)] [∀ i, HasStereotypeMul (A i)] :
    HasStereotypeMul (∀ i, A i) where
  exists_nhds_zero_mul U hU S hS := by
    classical
    have _ : Fintype ι := Fintype.ofFinite ι
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨I, t, ht, hUsub⟩ := hU
    have hSi : ∀ i : ι, (fun f : ∀ j, A j ↦ f i) '' S ∈ totallyBoundedSets (A i) := fun i ↦ by
      rw [totallyBoundedSets_def] at hS ⊢
      let _ : UniformSpace (∀ j, A j) := IsTopologicalAddGroup.rightUniformSpace (∀ j, A j)
      have _ : IsUniformAddGroup (∀ j, A j) := isUniformAddGroup_of_addCommGroup
      let _ : UniformSpace (A i) := IsTopologicalAddGroup.rightUniformSpace (A i)
      have _ : IsUniformAddGroup (A i) := isUniformAddGroup_of_addCommGroup
      have huc : UniformContinuous (Pi.evalAddMonoidHom A i) :=
        uniformContinuous_addMonoidHom_of_continuous (continuous_apply i)
      exact TotallyBounded.image hS huc
    choose V hV hVL hVR using fun i : ι ↦
      HasStereotypeMul.exists_nhds_zero_mul (t i) (ht i) _ (hSi i)
    refine ⟨(I : Set ι).pi V, set_pi_mem_nhds I.finite_toSet fun i _ ↦ hV i, ?_, ?_⟩
    · intro z hz
      rcases Set.mem_mul.mp hz with ⟨v, hv, s, hs, rfl⟩
      have hp : v * s ∈ (I : Set ι).pi t := fun i hi ↦
        hVL i (Set.mul_mem_mul (hv i hi) ⟨s, hs, rfl⟩)
      exact hUsub hp
    · intro z hz
      rcases Set.mem_mul.mp hz with ⟨s, hs, v, hv, rfl⟩
      have hp : s * v ∈ (I : Set ι).pi t := fun i hi ↦
        hVR i (Set.mul_mem_mul ⟨s, hs, rfl⟩ (hv i hi))
      exact hUsub hp

end StereotypeMultiplication

section StereotypeAlgebraClasses

/-- A unital **stereotype algebra** over `𝕜` (`[RCLike 𝕜]`): a topological `𝕜`-algebra whose
underlying topological vector space is a stereotype space and whose multiplication satisfies
`HasStereotypeMul`. -/
class IsStereotypeAlgebra (𝕜 : Type u) (A : Type v) [RCLike 𝕜] [Ring A] [Algebra 𝕜 A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A] : Prop where
  /-- Underlying stereotype space property. -/
  [toIsStereotypeSpace : IsStereotypeSpace 𝕜 A]
  /-- Stereotype (totally-bounded hypocontinuous) multiplication property. -/
  [toHasStereotypeMul : HasStereotypeMul A]

attribute [instance] IsStereotypeAlgebra.toIsStereotypeSpace IsStereotypeAlgebra.toHasStereotypeMul

/-- A unital **involutive stereotype algebra** over `𝕜`: a stereotype algebra equipped with a
continuous `𝕜`-semilinear ring involution `star`. -/
class IsInvolutiveStereotypeAlgebra (𝕜 : Type u) (A : Type v) [RCLike 𝕜] [Ring A] [Algebra 𝕜 A]
    [StarRing A] [StarModule 𝕜 A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul 𝕜 A] : Prop extends IsStereotypeAlgebra 𝕜 A where
  /-- Continuity of the involution `star`. -/
  [toContinuousStar : ContinuousStar A]

attribute [instance] IsInvolutiveStereotypeAlgebra.toContinuousStar

/-- Every `RCLike` scalar field `𝕜` is a stereotype algebra over itself. -/
instance instIsStereotypeAlgebraSelf (𝕜 : Type u) [RCLike 𝕜] : IsStereotypeAlgebra 𝕜 𝕜 where
  toIsStereotypeSpace := inferInstance
  toHasStereotypeMul := HasStereotypeMul.of_complete_continuousMul

/-- Every `RCLike` scalar field `𝕜` is an involutive stereotype algebra over itself. -/
instance instIsInvolutiveStereotypeAlgebraSelf (𝕜 : Type u) [RCLike 𝕜] :
    IsInvolutiveStereotypeAlgebra 𝕜 𝕜 where

/-- Binary product of stereotype algebras. -/
instance instIsStereotypeAlgebraProd {𝕜 : Type u} [RCLike 𝕜] {A : Type v} {B : Type w}
    [Ring A] [Algebra 𝕜 A] [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
    [IsStereotypeAlgebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousSMul 𝕜 B]
    [IsStereotypeAlgebra 𝕜 B] : IsStereotypeAlgebra 𝕜 (A × B) where

/-- Binary product of involutive stereotype algebras. -/
instance instIsInvolutiveStereotypeAlgebraProd {𝕜 : Type u} [RCLike 𝕜] {A : Type v} {B : Type w}
    [Ring A] [Algebra 𝕜 A] [StarRing A] [StarModule 𝕜 A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A] [IsInvolutiveStereotypeAlgebra 𝕜 A]
    [Ring B] [Algebra 𝕜 B] [StarRing B] [StarModule 𝕜 B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [ContinuousSMul 𝕜 B] [IsInvolutiveStereotypeAlgebra 𝕜 B] :
    IsInvolutiveStereotypeAlgebra 𝕜 (A × B) where

/-- Finite product `∀ i, A i` of stereotype algebras (in particular `ι → 𝕜`). -/
instance instIsStereotypeAlgebraPi {𝕜 : Type u} [RCLike 𝕜] {ι : Type*} [Finite ι]
    {A : ι → Type v} [∀ i, Ring (A i)] [∀ i, Algebra 𝕜 (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalAddGroup (A i)] [∀ i, ContinuousSMul 𝕜 (A i)]
    [∀ i, IsStereotypeAlgebra 𝕜 (A i)] : IsStereotypeAlgebra 𝕜 (∀ i, A i) where

/-- Finite product `∀ i, A i` of involutive stereotype algebras. -/
instance instIsInvolutiveStereotypeAlgebraPi {𝕜 : Type u} [RCLike 𝕜] {ι : Type*} [Finite ι]
    {A : ι → Type v} [∀ i, Ring (A i)] [∀ i, Algebra 𝕜 (A i)] [∀ i, StarRing (A i)]
    [∀ i, StarModule 𝕜 (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalAddGroup (A i)]
    [∀ i, ContinuousSMul 𝕜 (A i)] [∀ i, IsInvolutiveStereotypeAlgebra 𝕜 (A i)] :
    IsInvolutiveStereotypeAlgebra 𝕜 (∀ i, A i) where

/-- Every Hausdorff finite-dimensional topological `⋆`-algebra over `𝕜` with continuous
multiplication and continuous involution is an involutive stereotype algebra. -/
theorem IsInvolutiveStereotypeAlgebra.of_finiteDimensional (𝕜 : Type u) [RCLike 𝕜] {A : Type v}
    [Ring A] [Algebra 𝕜 A] [StarRing A] [StarModule 𝕜 A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A] [T2Space A] [FiniteDimensional 𝕜 A]
    [ContinuousMul A] [ContinuousStar A] : IsInvolutiveStereotypeAlgebra 𝕜 A :=
  have _ : IsStereotypeSpace 𝕜 A := IsStereotypeSpace.of_finiteDimensional
  have _ : HasStereotypeMul A := HasStereotypeMul.of_finiteDimensional 𝕜
  {}

/-- **Matrix involutive stereotype algebra**: for every finite index type `n`, `Matrix n n ℂ` is an
involutive stereotype algebra over `ℂ`. -/
instance instIsInvolutiveStereotypeAlgebraMatrix {n : Type*} [Fintype n] [DecidableEq n] :
    IsInvolutiveStereotypeAlgebra ℂ (Matrix n n ℂ) :=
  IsInvolutiveStereotypeAlgebra.of_finiteDimensional ℂ

/-- **Noncommutative witness**: `Matrix (Fin 2) (Fin 2) ℂ` is a noncommutative involutive
stereotype algebra over `ℂ`. -/
theorem exists_noncomm_involutiveStereotypeAlgebra :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![1, 0; 0, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h01

end StereotypeAlgebraClasses

section NilpotentJetAlgebras

/-- Bounded multi-index set `ℕ[m] = ∏_{i=1}^d {0, …, m_i}` for `m : Fin d → ℕ`. -/
abbrev JetMultiIndex {d : ℕ} (m : Fin d → ℕ) : Type :=
  ∀ i : Fin d, Fin (m i + 1)

/-- The **truncated nilpotent jet algebra** `B[m]` associated to a multi-index `m : Fin d → ℕ` and
an algebra `B`, consisting of families `(x_k)_{k ∈ JetMultiIndex m}` with truncated Cauchy
convolution `(x * y)_k = ∑_{p + q = k} x_p * y_q` and componentwise involution `(x⋆)_k = (x_k)⋆`. -/
structure NilpotentJetAlgebra {d : ℕ} (m : Fin d → ℕ) (B : Type v) where
  /-- Construct an element of `B[m]` from its multi-index coefficient family. -/
  ofCoeff ::
  /-- Coefficient family indexed by `JetMultiIndex m`. -/
  coeff : JetMultiIndex m → B

namespace NilpotentJetAlgebra

variable {d : ℕ} {m : Fin d → ℕ}

@[ext]
theorem ext {B : Type v} {x y : NilpotentJetAlgebra m B}
    (h : ∀ k : JetMultiIndex m, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y; congr 1; exact funext h

@[simp]
theorem coeff_ofCoeff {B : Type v} (f : JetMultiIndex m → B) (k : JetMultiIndex m) :
    (ofCoeff f).coeff k = f k := by rfl

@[simp]
theorem jetMultiIndex_zero_apply (i : Fin d) : ((0 : JetMultiIndex m) i : ℕ) = 0 := by rfl

/-- Decomposition pairs `(p, q)` of multi-indices summing coordinatewise to `k`. -/
def convPairs (m : Fin d → ℕ) (k : JetMultiIndex m) :
    Finset (JetMultiIndex m × JetMultiIndex m) :=
  Finset.univ.filter fun pq ↦ ∀ i : Fin d, (pq.1 i : ℕ) + (pq.2 i : ℕ) = (k i : ℕ)

@[simp]
theorem mem_convPairs_iff {k : JetMultiIndex m} {pq : JetMultiIndex m × JetMultiIndex m} :
    pq ∈ convPairs m k ↔ ∀ i : Fin d, (pq.1 i : ℕ) + (pq.2 i : ℕ) = (k i : ℕ) := by
  simp [convPairs]

instance instSMul {R : Type*} {B : Type v} [SMul R B] : SMul R (NilpotentJetAlgebra m B) :=
  ⟨fun c x ↦ ⟨c • x.coeff⟩⟩

@[simp]
theorem coeff_smul {R : Type*} {B : Type v} [SMul R B] (c : R) (x : NilpotentJetAlgebra m B)
    (k : JetMultiIndex m) : (c • x).coeff k = c • x.coeff k := by rfl

instance instStar {B : Type v} [Star B] : Star (NilpotentJetAlgebra m B) :=
  ⟨fun x ↦ ⟨fun k ↦ star (x.coeff k)⟩⟩

@[simp]
theorem coeff_star {B : Type v} [Star B] (x : NilpotentJetAlgebra m B) (k : JetMultiIndex m) :
    (star x).coeff k = star (x.coeff k) := by rfl

section RingAndStar

variable {B : Type v} [Ring B]

instance instZero : Zero (NilpotentJetAlgebra m B) := ⟨⟨0⟩⟩

instance instOne : One (NilpotentJetAlgebra m B) := ⟨⟨fun k ↦ if k = 0 then 1 else 0⟩⟩

instance instAdd : Add (NilpotentJetAlgebra m B) := ⟨fun x y ↦ ⟨x.coeff + y.coeff⟩⟩

instance instNeg : Neg (NilpotentJetAlgebra m B) := ⟨fun x ↦ ⟨-x.coeff⟩⟩

instance instSub : Sub (NilpotentJetAlgebra m B) := ⟨fun x y ↦ ⟨x.coeff - y.coeff⟩⟩

instance instMul : Mul (NilpotentJetAlgebra m B) :=
  ⟨fun x y ↦ ⟨fun k ↦ ∑ pq ∈ convPairs m k, x.coeff pq.1 * y.coeff pq.2⟩⟩

@[simp] theorem coeff_zero (k : JetMultiIndex m) :
    (0 : NilpotentJetAlgebra m B).coeff k = 0 := by rfl

@[simp] theorem coeff_one (k : JetMultiIndex m) :
    (1 : NilpotentJetAlgebra m B).coeff k = if k = 0 then 1 else 0 := by rfl

@[simp] theorem coeff_add (x y : NilpotentJetAlgebra m B) (k : JetMultiIndex m) :
    (x + y).coeff k = x.coeff k + y.coeff k := by rfl

@[simp] theorem coeff_neg (x : NilpotentJetAlgebra m B) (k : JetMultiIndex m) :
    (-x).coeff k = -x.coeff k := by rfl

@[simp] theorem coeff_sub (x y : NilpotentJetAlgebra m B) (k : JetMultiIndex m) :
    (x - y).coeff k = x.coeff k - y.coeff k := by rfl

@[simp] theorem coeff_mul (x y : NilpotentJetAlgebra m B) (k : JetMultiIndex m) :
    (x * y).coeff k = ∑ pq ∈ convPairs m k, x.coeff pq.1 * y.coeff pq.2 := by rfl

instance instRing : Ring (NilpotentJetAlgebra m B) where
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by
    ext k
    simp only [coeff_mul, coeff_add, mul_add, Finset.sum_add_distrib]
  right_distrib a b c := by
    ext k
    simp only [coeff_mul, coeff_add, add_mul, Finset.sum_add_distrib]
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  one_mul x := by
    ext k
    rw [coeff_mul, Finset.sum_eq_single (0, k)]
    · simp
    · rintro ⟨p, q⟩ hpq hne
      by_cases hp0 : p = 0
      · subst hp0
        exfalso
        apply hne
        refine Prod.ext rfl (funext fun i ↦ Fin.ext ?_)
        simpa using mem_convPairs_iff.mp hpq i
      · simp [hp0]
    · intro hnot
      exfalso
      exact hnot (mem_convPairs_iff.mpr fun i ↦ zero_add (k i : ℕ))
  mul_one x := by
    ext k
    rw [coeff_mul, Finset.sum_eq_single (k, 0)]
    · simp
    · rintro ⟨p, q⟩ hpq hne
      by_cases hq0 : q = 0
      · subst hq0
        exfalso
        apply hne
        refine Prod.ext (funext fun i ↦ Fin.ext ?_) rfl
        simpa using mem_convPairs_iff.mp hpq i
      · simp [hq0]
    · intro hnot
      exfalso
      exact hnot (mem_convPairs_iff.mpr fun i ↦ add_zero (k i : ℕ))
  mul_assoc a b c := by
    ext k
    simp only [coeff_mul, Finset.sum_mul, Finset.mul_sum]
    let triples : Finset (JetMultiIndex m × JetMultiIndex m × JetMultiIndex m) :=
      Finset.univ.filter fun pqr ↦
        ∀ i : Fin d, (pqr.1 i : ℕ) + (pqr.2.1 i : ℕ) + (pqr.2.2 i : ℕ) = (k i : ℕ)
    have hL :
        (∑ x ∈ (convPairs m k).sigma (fun ur ↦ convPairs m ur.1),
          a.coeff x.2.1 * b.coeff x.2.2 * c.coeff x.1.2) =
        ∑ pqr ∈ triples, a.coeff pqr.1 * b.coeff pqr.2.1 * c.coeff pqr.2.2 := by
      refine Finset.sum_bij (fun x _ ↦ (x.2.1, x.2.2, x.1.2)) ?_ ?_ ?_ fun _ _ ↦ rfl
      · rintro ⟨⟨u, r⟩, ⟨p, q⟩⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hur, hpq⟩
        simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        rw [mem_convPairs_iff.mp hpq i, mem_convPairs_iff.mp hur i]
      · rintro ⟨⟨u₁, r₁⟩, ⟨p₁, q₁⟩⟩ hx₁ ⟨⟨u₂, r₂⟩, ⟨p₂, q₂⟩⟩ hx₂ heq
        rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
        rcases Finset.mem_sigma.mp hx₁ with ⟨_, hpq₁⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨_, hpq₂⟩
        have hu : u₁ = u₂ := funext fun i ↦ Fin.ext <| by
          rw [← mem_convPairs_iff.mp hpq₁ i, ← mem_convPairs_iff.mp hpq₂ i]
        subst hu; rfl
      · rintro ⟨p, q, r⟩ hpqr
        simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at hpqr
        let u : JetMultiIndex m := fun i ↦
          ⟨(p i : ℕ) + (q i : ℕ), by have hk := (k i).isLt; have hi := hpqr i; omega⟩
        refine ⟨⟨(u, r), (p, q)⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
        · exact mem_convPairs_iff.mpr fun i ↦ hpqr i
        · exact mem_convPairs_iff.mpr fun i ↦ rfl
    have hR :
        (∑ x ∈ (convPairs m k).sigma (fun pv ↦ convPairs m pv.2),
          a.coeff x.1.1 * (b.coeff x.2.1 * c.coeff x.2.2)) =
        ∑ pqr ∈ triples, a.coeff pqr.1 * b.coeff pqr.2.1 * c.coeff pqr.2.2 := by
      refine Finset.sum_bij (fun x _ ↦ (x.1.1, x.2.1, x.2.2)) ?_ ?_ ?_
        fun _ _ ↦ (mul_assoc _ _ _).symm
      · rintro ⟨⟨p, v⟩, ⟨q, r⟩⟩ hx
        rcases Finset.mem_sigma.mp hx with ⟨hpv, hqr⟩
        simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        rw [add_assoc, mem_convPairs_iff.mp hqr i, mem_convPairs_iff.mp hpv i]
      · rintro ⟨⟨p₁, v₁⟩, ⟨q₁, r₁⟩⟩ hx₁ ⟨⟨p₂, v₂⟩, ⟨q₂, r₂⟩⟩ hx₂ heq
        rcases Prod.mk.inj heq with ⟨rfl, heq'⟩
        rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
        rcases Finset.mem_sigma.mp hx₁ with ⟨_, hqr₁⟩
        rcases Finset.mem_sigma.mp hx₂ with ⟨_, hqr₂⟩
        have hv : v₁ = v₂ := funext fun i ↦ Fin.ext <| by
          rw [← mem_convPairs_iff.mp hqr₁ i, ← mem_convPairs_iff.mp hqr₂ i]
        subst hv; rfl
      · rintro ⟨p, q, r⟩ hpqr
        simp only [triples, Finset.mem_filter, Finset.mem_univ, true_and] at hpqr
        let v : JetMultiIndex m := fun i ↦
          ⟨(q i : ℕ) + (r i : ℕ), by have hk := (k i).isLt; have hi := hpqr i; omega⟩
        refine ⟨⟨(p, v), (q, r)⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
        · exact mem_convPairs_iff.mpr fun i ↦ by rw [← add_assoc, hpqr i]
        · exact mem_convPairs_iff.mpr fun i ↦ rfl
    rw [Finset.sum_sigma] at hL hR
    exact hL.trans hR.symm

instance instModule {R : Type*} [Semiring R] [Module R B] :
    Module R (NilpotentJetAlgebra m B) where
  one_smul _ := by ext; exact one_smul R _
  mul_smul _ _ _ := by ext; exact mul_smul _ _ _
  smul_zero _ := by ext; exact smul_zero _
  smul_add _ _ _ := by ext; exact smul_add _ _ _
  add_smul _ _ _ := by ext; exact add_smul _ _ _
  zero_smul _ := by ext; exact zero_smul R _

instance instIsScalarTower {R S : Type*} [SMul R S] [SMul R B] [SMul S B] [IsScalarTower R S B] :
    IsScalarTower R S (NilpotentJetAlgebra m B) :=
  ⟨fun r s x ↦ by ext k; exact smul_assoc r s (x.coeff k)⟩

instance instAlgebra {R : Type*} [CommSemiring R] [Algebra R B] :
    Algebra R (NilpotentJetAlgebra m B) :=
  Algebra.ofModule
    (fun r x y ↦ by ext k; simp [coeff_mul, Finset.smul_sum])
    (fun r x y ↦ by ext k; simp [coeff_mul, Finset.smul_sum])

instance instStarRing [StarRing B] : StarRing (NilpotentJetAlgebra m B) where
  star_involutive x := by ext k; exact star_star (x.coeff k)
  star_add x y := by ext k; exact star_add (x.coeff k) (y.coeff k)
  star_mul x y := by
    ext k
    simp only [coeff_star, coeff_mul, star_sum, star_mul]
    refine Finset.sum_bij (fun pq _ ↦ (pq.2, pq.1)) ?_ ?_ ?_ fun _ _ ↦ rfl
    · rintro ⟨p, q⟩ hpq
      exact mem_convPairs_iff.mpr fun i ↦ by rw [add_comm, mem_convPairs_iff.mp hpq i]
    · rintro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
    · rintro ⟨p, q⟩ hpq
      exact ⟨(q, p), mem_convPairs_iff.mpr fun i ↦ by rw [add_comm, mem_convPairs_iff.mp hpq i],
        rfl⟩

instance instStarModule {R : Type*} [Star R] [Star B] [SMul R B] [StarModule R B] :
    StarModule R (NilpotentJetAlgebra m B) where
  star_smul r x := by ext k; exact star_smul r (x.coeff k)

/-- Canonical `⋆`-algebra inclusion `B →⋆ₐ[R] B[m]` into degree `0`. -/
def constantStarAlgHom (R : Type*) [CommSemiring R] [Algebra R B] [StarRing B] :
    B →⋆ₐ[R] NilpotentJetAlgebra m B where
  toFun b := ⟨fun k ↦ if k = 0 then b else 0⟩
  map_one' := rfl
  map_mul' b₁ b₂ := by
    ext k
    rw [coeff_mul]
    by_cases hk : k = 0
    · subst hk
      rw [Finset.sum_eq_single (0, 0)]
      · simp
      · rintro ⟨p, q⟩ hpq hne
        have hp0 : p = 0 := funext fun i ↦ Fin.ext <| by
          have hi : (p i : ℕ) + (q i : ℕ) = 0 := mem_convPairs_iff.mp hpq i
          rw [jetMultiIndex_zero_apply]
          omega
        have hq0 : q = 0 := funext fun i ↦ Fin.ext <| by
          have hi : (p i : ℕ) + (q i : ℕ) = 0 := mem_convPairs_iff.mp hpq i
          rw [jetMultiIndex_zero_apply]
          omega
        exact absurd (Prod.ext hp0 hq0) hne
      · intro hnot; exact absurd (mem_convPairs_iff.mpr fun _ ↦ rfl) hnot
    · simp only [hk, ↓reduceIte]
      refine (Finset.sum_eq_zero ?_).symm
      rintro ⟨p, q⟩ hpq
      by_cases hp0 : p = 0
      · subst hp0
        have hq : q ≠ 0 := by
          intro hq0; subst hq0
          exact hk (funext fun i ↦ Fin.ext <| (mem_convPairs_iff.mp hpq i).symm)
        simp [hq]
      · simp [hp0]
  map_zero' := by ext k; simp
  map_add' b₁ b₂ := by ext k; simp only [coeff_add]; split_ifs <;> simp
  commutes' r := by
    ext k
    simp only [Algebra.algebraMap_eq_smul_one, coeff_smul, coeff_one]
    split_ifs <;> simp
  map_star' b := by ext k; simp only [coeff_star]; split_ifs <;> simp

/-- Canonical `⋆`-algebra augmentation `B[m] →⋆ₐ[R] B` projecting onto degree `0`. -/
def augmentationStarAlgHom (R : Type*) [CommSemiring R] [Algebra R B] [StarRing B] :
    NilpotentJetAlgebra m B →⋆ₐ[R] B where
  toFun x := x.coeff 0
  map_one' := by simp
  map_mul' x y := by
    rw [coeff_mul, Finset.sum_eq_single (0, 0)]
    · rintro ⟨p, q⟩ hpq hne
      have hp0 : p = 0 := funext fun i ↦ Fin.ext <| by
        have hi : (p i : ℕ) + (q i : ℕ) = 0 := mem_convPairs_iff.mp hpq i
        rw [jetMultiIndex_zero_apply]
        omega
      have hq0 : q = 0 := funext fun i ↦ Fin.ext <| by
        have hi : (p i : ℕ) + (q i : ℕ) = 0 := mem_convPairs_iff.mp hpq i
        rw [jetMultiIndex_zero_apply]
        omega
      exact absurd (Prod.ext hp0 hq0) hne
    · intro hnot; exact absurd (mem_convPairs_iff.mpr fun _ ↦ rfl) hnot
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]
  map_star' _ := rfl

@[simp]
theorem augmentation_comp_constant (R : Type*) [CommSemiring R] [Algebra R B] [StarRing B] :
    (augmentationStarAlgHom R : NilpotentJetAlgebra m B →⋆ₐ[R] B).comp
      (constantStarAlgHom R) = StarAlgHom.id R B := by
  ext b
  change (constantStarAlgHom R b : NilpotentJetAlgebra m B).coeff 0 = b
  simp [constantStarAlgHom]

/-- Unit multi-index along coordinate `i` when `1 ≤ m i`. -/
def unitMultiIndex (i : Fin d) (hi : 1 ≤ m i) : JetMultiIndex m :=
  fun j ↦ if h : j = i then ⟨1, by subst h; omega⟩ else 0

variable (B) in
/-- The `i`-th adjoined nilpotent generator `τ_i ∈ B[m]` (when `1 ≤ m i`). -/
def generator (i : Fin d) (hi : 1 ≤ m i) : NilpotentJetAlgebra m B :=
  ⟨fun k ↦ if k = unitMultiIndex i hi then 1 else 0⟩

/-- Every jet generator `τ_i` is self-adjoint (`star τ_i = τ_i`). -/
theorem isSelfAdjoint_generator [StarRing B] (i : Fin d) (hi : 1 ≤ m i) :
    IsSelfAdjoint (generator (m := m) B i hi) := by
  ext k; simp [generator]; split_ifs <;> simp

/-- Every jet generator `τ_i` commutes with all elements of `B[m]`. -/
theorem generator_comm (i : Fin d) (hi : 1 ≤ m i) (x : NilpotentJetAlgebra m B) :
    generator (m := m) B i hi * x = x * generator (m := m) B i hi := by
  ext k
  simp only [coeff_mul, generator]
  by_cases hki : 1 ≤ (k i : ℕ)
  · let ksub : JetMultiIndex m := fun j ↦
      if h : j = i then ⟨(k j : ℕ) - 1, by have hlt := (k j).isLt; omega⟩ else k j
    have hsum1 : ∀ j : Fin d, (unitMultiIndex i hi j : ℕ) + (ksub j : ℕ) = (k j : ℕ) := by
      intro j
      simp only [unitMultiIndex, ksub]
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    have hsum2 : ∀ j : Fin d, (ksub j : ℕ) + (unitMultiIndex i hi j : ℕ) = (k j : ℕ) :=
      fun j ↦ by rw [add_comm, hsum1 j]
    rw [Finset.sum_eq_single (unitMultiIndex i hi, ksub),
      Finset.sum_eq_single (ksub, unitMultiIndex i hi)]
    · simp
    · rintro ⟨p, q⟩ hpq hne
      by_cases hq : q = unitMultiIndex i hi
      · have hp : p = ksub := funext fun j ↦ Fin.ext <| by
          have hj := mem_convPairs_iff.mp hpq j
          dsimp at hj
          rw [hq] at hj
          have h2 := hsum2 j
          omega
        exact absurd (Prod.ext hp hq) hne
      · simp [hq]
    · intro hnot; exact absurd (mem_convPairs_iff.mpr hsum2) hnot
    · rintro ⟨p, q⟩ hpq hne
      by_cases hp : p = unitMultiIndex i hi
      · have hq : q = ksub := funext fun j ↦ Fin.ext <| by
          have hj := mem_convPairs_iff.mp hpq j
          dsimp at hj
          rw [hp] at hj
          have h1 := hsum1 j
          omega
        exact absurd (Prod.ext hp hq) hne
      · simp [hp]
    · intro hnot; exact absurd (mem_convPairs_iff.mpr hsum1) hnot
  · have hk0 : (k i : ℕ) = 0 := by omega
    have hL : (∑ pq ∈ convPairs m k,
        (if pq.1 = unitMultiIndex i hi then (1 : B) else 0) * x.coeff pq.2) = 0 := by
      refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
      have hp : p ≠ unitMultiIndex i hi := by
        intro heq
        have hi_eq := mem_convPairs_iff.mp hpq i
        dsimp at hi_eq
        rw [heq, hk0] at hi_eq
        simp [unitMultiIndex] at hi_eq
      simp [hp]
    have hR : (∑ pq ∈ convPairs m k,
        x.coeff pq.1 * (if pq.2 = unitMultiIndex i hi then (1 : B) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
      have hq : q ≠ unitMultiIndex i hi := by
        intro heq
        have hi_eq := mem_convPairs_iff.mp hpq i
        dsimp at hi_eq
        rw [heq, hk0] at hi_eq
        simp [unitMultiIndex] at hi_eq
      simp [hq]
    exact hL.trans hR.symm

private lemma coeff_generator_pow_eq_zero_of_lt (i : Fin d) (hi : 1 ≤ m i) :
    ∀ (n : ℕ) (k : JetMultiIndex m), (k i : ℕ) < n →
      ((generator (m := m) B i hi) ^ n).coeff k = 0
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun ⟨p, q⟩ hpq ↦ ?_
    by_cases hq : q = unitMultiIndex i hi
    · subst hq
      have hpi : (p i : ℕ) < n := by
        have heq := mem_convPairs_iff.mp hpq i
        dsimp at heq
        simp [unitMultiIndex] at heq
        omega
      rw [coeff_generator_pow_eq_zero_of_lt i hi n p hpi, zero_mul]
    · simp [generator, hq]

/-- **Nilpotency bound**: `(τ_i)^(m_i + 1) = 0` in `B[m]`. -/
theorem generator_pow_succ_eq_zero (i : Fin d) (hi : 1 ≤ m i) :
    (generator (m := m) B i hi) ^ (m i + 1) = 0 := by
  ext k
  exact coeff_generator_pow_eq_zero_of_lt i hi (m i + 1) k (k i).isLt

end RingAndStar

section Topology

instance instTopologicalSpace {B : Type v} [TopologicalSpace B] :
    TopologicalSpace (NilpotentJetAlgebra m B) :=
  TopologicalSpace.induced coeff inferInstance

theorem isInducing_coeff {B : Type v} [TopologicalSpace B] :
    Topology.IsInducing (coeff : NilpotentJetAlgebra m B → _) :=
  ⟨rfl⟩

theorem isEmbedding_coeff {B : Type v} [TopologicalSpace B] :
    Topology.IsEmbedding (coeff : NilpotentJetAlgebra m B → _) :=
  ⟨isInducing_coeff, fun _ _ h ↦ ext (congr_fun h)⟩

instance instT2Space {B : Type v} [TopologicalSpace B] [T2Space B] :
    T2Space (NilpotentJetAlgebra m B) :=
  isEmbedding_coeff.t2Space

section TopologicalRing

variable {B : Type v} [Ring B] [TopologicalSpace B]

instance instIsTopologicalAddGroup [IsTopologicalAddGroup B] :
    IsTopologicalAddGroup (NilpotentJetAlgebra m B) where
  continuous_add := by
    rw [isInducing_coeff.continuous_iff]
    exact (isInducing_coeff.continuous.comp continuous_fst).add
      (isInducing_coeff.continuous.comp continuous_snd)
  continuous_neg := by
    rw [isInducing_coeff.continuous_iff]
    exact isInducing_coeff.continuous.neg

private lemma continuous_sum_finset {X α : Type*} [TopologicalSpace X] [ContinuousAdd B]
    (s : Finset α) (F : α → X → B) (hF : ∀ a ∈ s, Continuous (F a)) :
    Continuous (fun x : X ↦ ∑ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hhead : Continuous (fun x : X ↦ F a x) := hF a (Finset.mem_insert_self a s)
    have htail : Continuous (fun x : X ↦ ∑ b ∈ s, F b x) :=
      ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
    have hsum : Continuous (fun x : X ↦ F a x + ∑ b ∈ s, F b x) := hhead.add htail
    simpa only [Finset.sum_insert ha] using hsum

instance instContinuousMul [ContinuousAdd B] [ContinuousMul B] :
    ContinuousMul (NilpotentJetAlgebra m B) where
  continuous_mul := by
    rw [isInducing_coeff.continuous_iff]
    refine continuous_pi fun k ↦ continuous_sum_finset (convPairs m k) _ fun pq _ ↦ ?_
    have h1 : Continuous (fun xy : NilpotentJetAlgebra m B × NilpotentJetAlgebra m B ↦
        xy.1.coeff pq.1) :=
      (continuous_apply pq.1).comp (isInducing_coeff.continuous.comp continuous_fst)
    have h2 : Continuous (fun xy : NilpotentJetAlgebra m B × NilpotentJetAlgebra m B ↦
        xy.2.coeff pq.2) :=
      (continuous_apply pq.2).comp (isInducing_coeff.continuous.comp continuous_snd)
    exact h1.mul h2

instance instContinuousSMul {R : Type*} [Semiring R] [Module R B] [TopologicalSpace R]
    [ContinuousSMul R B] : ContinuousSMul R (NilpotentJetAlgebra m B) where
  continuous_smul := by
    rw [isInducing_coeff.continuous_iff]
    refine continuous_pi fun k ↦ ?_
    exact continuous_fst.smul
      ((continuous_apply k).comp (isInducing_coeff.continuous.comp continuous_snd))

instance instContinuousStar [Star B] [ContinuousStar B] :
    ContinuousStar (NilpotentJetAlgebra m B) where
  continuous_star := by
    rw [isInducing_coeff.continuous_iff]
    exact continuous_pi fun k ↦ ((continuous_apply k).comp isInducing_coeff.continuous).star

/-- Linear equivalence `NilpotentJetAlgebra m B ≃L[𝕜] (JetMultiIndex m → B)` of underlying
topological modules. -/
def coeffContinuousLinearEquiv (𝕜 : Type u) [RCLike 𝕜] [Algebra 𝕜 B] :
    NilpotentJetAlgebra m B ≃L[𝕜] (JetMultiIndex m → B) where
  toFun := coeff
  invFun := ofCoeff
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isInducing_coeff.continuous
  continuous_invFun := continuous_induced_rng.mpr continuous_id

/-- Whenever `B` is a Hausdorff finite-dimensional `⋆`-algebra over `𝕜` with continuous
multiplication and involution, `NilpotentJetAlgebra m B` is an involutive stereotype algebra. -/
instance instIsInvolutiveStereotypeAlgebraOfFiniteDimensional {𝕜 : Type u} [RCLike 𝕜]
    [Algebra 𝕜 B] [StarRing B] [StarModule 𝕜 B] [IsTopologicalAddGroup B] [ContinuousSMul 𝕜 B]
    [T2Space B] [FiniteDimensional 𝕜 B] [ContinuousMul B] [ContinuousStar B] :
    IsInvolutiveStereotypeAlgebra 𝕜 (NilpotentJetAlgebra m B) := by
  have _ : FiniteDimensional 𝕜 (NilpotentJetAlgebra m B) :=
    Module.Finite.equiv
      ((coeffContinuousLinearEquiv 𝕜 : NilpotentJetAlgebra m B ≃L[𝕜] (JetMultiIndex m → B))
        |>.toLinearEquiv.symm)
  exact IsInvolutiveStereotypeAlgebra.of_finiteDimensional 𝕜

end TopologicalRing

end Topology

end NilpotentJetAlgebra

end NilpotentJetAlgebras

section BundledCategoriesAndTestClasses

/-- Bundled category `SteAlg_𝕜` of unital stereotype algebras over `𝕜` with continuous unital
`𝕜`-algebra homomorphisms as morphisms. -/
structure StereotypeAlgCat (𝕜 : Type u) [RCLike 𝕜] where
  /-- Underlying carrier type. -/
  carrier : Type (max u v)
  [ring : Ring carrier]
  [algebra : Algebra 𝕜 carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalAddGroup : IsTopologicalAddGroup carrier]
  [continuousSMul : ContinuousSMul 𝕜 carrier]
  [isStereotypeAlgebra : IsStereotypeAlgebra 𝕜 carrier]

attribute [instance] StereotypeAlgCat.ring StereotypeAlgCat.algebra
  StereotypeAlgCat.topologicalSpace StereotypeAlgCat.isTopologicalAddGroup
  StereotypeAlgCat.continuousSMul StereotypeAlgCat.isStereotypeAlgebra

instance StereotypeAlgCat.instCoeSort (𝕜 : Type u) [RCLike 𝕜] :
    CoeSort (StereotypeAlgCat.{u, v} 𝕜) (Type (max u v)) :=
  ⟨StereotypeAlgCat.carrier⟩

/-- Morphisms in `StereotypeAlgCat 𝕜`: continuous `𝕜`-algebra homomorphisms. -/
structure StereotypeAlgCat.Hom {𝕜 : Type u} [RCLike 𝕜] (A B : StereotypeAlgCat.{u, v} 𝕜) where
  /-- Underlying algebra homomorphism. -/
  toAlgHom : A.carrier →ₐ[𝕜] B.carrier
  /-- Continuity of the algebra homomorphism. -/
  continuous_toFun : Continuous toAlgHom

instance StereotypeAlgCat.instCategory (𝕜 : Type u) [RCLike 𝕜] :
    Category.{max u v} (StereotypeAlgCat.{u, v} 𝕜) where
  Hom A B := StereotypeAlgCat.Hom A B
  id A := ⟨AlgHom.id 𝕜 A.carrier, continuous_id⟩
  comp f g := ⟨g.toAlgHom.comp f.toAlgHom, g.continuous_toFun.comp f.continuous_toFun⟩

@[ext]
theorem StereotypeAlgCat.hom_ext {𝕜 : Type u} [RCLike 𝕜] {A B : StereotypeAlgCat.{u, v} 𝕜}
    {f g : A ⟶ B} (h : ∀ a : A.carrier, f.toAlgHom a = g.toAlgHom a) : f = g := by
  cases f; cases g; congr 1; exact AlgHom.ext h

@[simp]
theorem StereotypeAlgCat.id_toAlgHom {𝕜 : Type u} [RCLike 𝕜] (A : StereotypeAlgCat.{u, v} 𝕜) :
    (𝟙 A : A ⟶ A).toAlgHom = AlgHom.id 𝕜 A.carrier := by rfl

@[simp]
theorem StereotypeAlgCat.comp_toAlgHom {𝕜 : Type u} [RCLike 𝕜]
    {A B C : StereotypeAlgCat.{u, v} 𝕜} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toAlgHom = g.toAlgHom.comp f.toAlgHom := by rfl

/-- Bundle a stereotype algebra `A` into `StereotypeAlgCat 𝕜`. -/
abbrev StereotypeAlgCat.of (𝕜 : Type u) (A : Type (max u v)) [RCLike 𝕜] [Ring A] [Algebra 𝕜 A]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousSMul 𝕜 A]
    [IsStereotypeAlgebra 𝕜 A] : StereotypeAlgCat.{u, v} 𝕜 :=
  ⟨A⟩

/-- The class `Dense` of morphisms with topologically dense range in `StereotypeAlgCat 𝕜`. -/
def StereotypeAlgCat.denseMorphisms (𝕜 : Type u) [RCLike 𝕜] :
    MorphismProperty (StereotypeAlgCat.{u, v} 𝕜) :=
  fun _ _ f ↦ DenseRange f.toAlgHom

@[simp]
theorem StereotypeAlgCat.denseMorphisms_iff {𝕜 : Type u} [RCLike 𝕜]
    {A B : StereotypeAlgCat.{u, v} 𝕜} (f : A ⟶ B) :
    StereotypeAlgCat.denseMorphisms 𝕜 f ↔ DenseRange f.toAlgHom := Iff.rfl

instance StereotypeAlgCat.instIsMultiplicativeDenseMorphisms (𝕜 : Type u) [RCLike 𝕜] :
    (StereotypeAlgCat.denseMorphisms.{u, v} 𝕜).IsMultiplicative where
  id_mem _ := denseRange_id
  comp_mem _ g hf hg := hg.comp hf g.continuous_toFun

/-- Bundled category `Ste⋆_𝕜` of unital involutive stereotype algebras over `𝕜` with continuous
unital `⋆`-algebra homomorphisms as morphisms. -/
structure InvStereotypeAlgCat (𝕜 : Type u) [RCLike 𝕜] where
  /-- Underlying carrier type. -/
  carrier : Type (max u v)
  [ring : Ring carrier]
  [algebra : Algebra 𝕜 carrier]
  [starRing : StarRing carrier]
  [starModule : StarModule 𝕜 carrier]
  [topologicalSpace : TopologicalSpace carrier]
  [isTopologicalAddGroup : IsTopologicalAddGroup carrier]
  [continuousSMul : ContinuousSMul 𝕜 carrier]
  [isInvolutiveStereotypeAlgebra : IsInvolutiveStereotypeAlgebra 𝕜 carrier]

attribute [instance] InvStereotypeAlgCat.ring InvStereotypeAlgCat.algebra
  InvStereotypeAlgCat.starRing InvStereotypeAlgCat.starModule
  InvStereotypeAlgCat.topologicalSpace InvStereotypeAlgCat.isTopologicalAddGroup
  InvStereotypeAlgCat.continuousSMul InvStereotypeAlgCat.isInvolutiveStereotypeAlgebra

instance InvStereotypeAlgCat.instCoeSort (𝕜 : Type u) [RCLike 𝕜] :
    CoeSort (InvStereotypeAlgCat.{u, v} 𝕜) (Type (max u v)) :=
  ⟨InvStereotypeAlgCat.carrier⟩

/-- Morphisms in `InvStereotypeAlgCat 𝕜`: continuous `⋆`-algebra homomorphisms. -/
structure InvStereotypeAlgCat.Hom {𝕜 : Type u} [RCLike 𝕜]
    (A B : InvStereotypeAlgCat.{u, v} 𝕜) where
  /-- Underlying `⋆`-algebra homomorphism. -/
  toStarAlgHom : A.carrier →⋆ₐ[𝕜] B.carrier
  /-- Continuity of the `⋆`-algebra homomorphism. -/
  continuous_toFun : Continuous toStarAlgHom

instance InvStereotypeAlgCat.instCategory (𝕜 : Type u) [RCLike 𝕜] :
    Category.{max u v} (InvStereotypeAlgCat.{u, v} 𝕜) where
  Hom A B := InvStereotypeAlgCat.Hom A B
  id A := ⟨StarAlgHom.id 𝕜 A.carrier, continuous_id⟩
  comp f g := ⟨g.toStarAlgHom.comp f.toStarAlgHom, g.continuous_toFun.comp f.continuous_toFun⟩

@[ext]
theorem InvStereotypeAlgCat.hom_ext {𝕜 : Type u} [RCLike 𝕜]
    {A B : InvStereotypeAlgCat.{u, v} 𝕜}
    {f g : A ⟶ B} (h : ∀ a : A.carrier, f.toStarAlgHom a = g.toStarAlgHom a) : f = g := by
  cases f; cases g; congr 1; exact StarAlgHom.ext h

@[simp]
theorem InvStereotypeAlgCat.id_toStarAlgHom {𝕜 : Type u} [RCLike 𝕜]
    (A : InvStereotypeAlgCat.{u, v} 𝕜) :
    (𝟙 A : A ⟶ A).toStarAlgHom = StarAlgHom.id 𝕜 A.carrier := by rfl

@[simp]
theorem InvStereotypeAlgCat.comp_toStarAlgHom {𝕜 : Type u} [RCLike 𝕜]
    {A B C : InvStereotypeAlgCat.{u, v} 𝕜} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).toStarAlgHom = g.toStarAlgHom.comp f.toStarAlgHom := by rfl

/-- Bundle an involutive stereotype algebra `A` into `InvStereotypeAlgCat 𝕜`. -/
abbrev InvStereotypeAlgCat.of (𝕜 : Type u) (A : Type (max u v)) [RCLike 𝕜] [Ring A] [Algebra 𝕜 A]
    [StarRing A] [StarModule 𝕜 A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul 𝕜 A] [IsInvolutiveStereotypeAlgebra 𝕜 A] :
    InvStereotypeAlgCat.{u, v} 𝕜 :=
  ⟨A⟩

/-- The class `Dense` of morphisms with topologically dense range in `InvStereotypeAlgCat 𝕜`. -/
def InvStereotypeAlgCat.denseMorphisms (𝕜 : Type u) [RCLike 𝕜] :
    MorphismProperty (InvStereotypeAlgCat.{u, v} 𝕜) :=
  fun _ _ f ↦ DenseRange f.toStarAlgHom

@[simp]
theorem InvStereotypeAlgCat.denseMorphisms_iff {𝕜 : Type u} [RCLike 𝕜]
    {A B : InvStereotypeAlgCat.{u, v} 𝕜} (f : A ⟶ B) :
    InvStereotypeAlgCat.denseMorphisms 𝕜 f ↔ DenseRange f.toStarAlgHom := Iff.rfl

instance InvStereotypeAlgCat.instIsMultiplicativeDenseMorphisms (𝕜 : Type u) [RCLike 𝕜] :
    (InvStereotypeAlgCat.denseMorphisms.{u, v} 𝕜).IsMultiplicative where
  id_mem _ := denseRange_id
  comp_mem _ g hf hg := hg.comp hf g.continuous_toFun

/-- **Continuous (`C⋆`) test morphism property** on `InvStereotypeAlgCat ℂ`: morphisms `A ⟶ C`
factoring through a continuous `⋆`-algebra homomorphism into a unital `C⋆`-algebra `B` followed by a
topological `⋆`-isomorphism into `C` (i.e., morphisms whose codomain admits a compatible unital
`C⋆`-algebra norm). -/
def InvStereotypeAlgCat.cstarTestMorphisms :
    MorphismProperty (InvStereotypeAlgCat.{0, v} ℂ) :=
  fun _ C _ ↦
    ∃ (B : Type v) (_ : CStarAlgebra B) (e : C.carrier ≃⋆ₐ[ℂ] B),
      Continuous e ∧ Continuous e.symm

@[simp]
theorem InvStereotypeAlgCat.cstarTestMorphisms_iff
    {A C : InvStereotypeAlgCat.{0, v} ℂ} (f : A ⟶ C) :
    InvStereotypeAlgCat.cstarTestMorphisms f ↔
      ∃ (B : Type v) (_ : CStarAlgebra B) (e : C.carrier ≃⋆ₐ[ℂ] B),
        Continuous e ∧ Continuous e.symm := Iff.rfl

/-- **Smooth (`C⋆[m]`) jet test morphism property** on `InvStereotypeAlgCat ℂ`: morphisms `A ⟶ C`
whose codomain `C` is topologically `⋆`-isomorphic to `NilpotentJetAlgebra m B` for some dimension
`d : ℕ`, multi-index `m : Fin d → ℕ`, and unital `C⋆`-algebra `B`. -/
def InvStereotypeAlgCat.smoothJetTestMorphisms :
    MorphismProperty (InvStereotypeAlgCat.{0, v} ℂ) :=
  fun _ C _ ↦
    ∃ (d : ℕ) (m : Fin d → ℕ) (B : Type v) (_ : CStarAlgebra B)
      (e : C.carrier ≃⋆ₐ[ℂ] NilpotentJetAlgebra m B),
      Continuous e ∧ Continuous e.symm

@[simp]
theorem InvStereotypeAlgCat.smoothJetTestMorphisms_iff
    {A C : InvStereotypeAlgCat.{0, v} ℂ} (f : A ⟶ C) :
    InvStereotypeAlgCat.smoothJetTestMorphisms f ↔
      ∃ (d : ℕ) (m : Fin d → ℕ) (B : Type v) (_ : CStarAlgebra B)
        (e : C.carrier ≃⋆ₐ[ℂ] NilpotentJetAlgebra m B),
        Continuous e ∧ Continuous e.symm := Iff.rfl

/-- Every `C⋆` test morphism is also a smooth jet test morphism (taking `d = 0`). -/
theorem InvStereotypeAlgCat.cstarTestMorphisms_le_smoothJetTestMorphisms :
    InvStereotypeAlgCat.cstarTestMorphisms.{v} ≤
      InvStereotypeAlgCat.smoothJetTestMorphisms.{v} := by
  rintro A C f ⟨B, hB, e, he, hesymm⟩
  let _ : CStarAlgebra B := hB
  let m₀ : Fin 0 → ℕ := Fin.elim0
  have huniq : ∀ k : JetMultiIndex m₀, k = 0 :=
    fun k ↦ funext fun i ↦ Fin.elim0 i
  let fwd0 : B →⋆ₐ[ℂ] NilpotentJetAlgebra m₀ B :=
    NilpotentJetAlgebra.constantStarAlgHom ℂ
  let bwd0 : NilpotentJetAlgebra m₀ B →⋆ₐ[ℂ] B :=
    NilpotentJetAlgebra.augmentationStarAlgHom ℂ
  let jEquiv : B ≃⋆ₐ[ℂ] NilpotentJetAlgebra m₀ B :=
    { toFun := fwd0
      invFun := bwd0
      left_inv := fun b ↦ by
        change (NilpotentJetAlgebra.constantStarAlgHom ℂ b : NilpotentJetAlgebra m₀ B).coeff 0 = b
        simp [NilpotentJetAlgebra.constantStarAlgHom]
      right_inv := fun x ↦ by
        ext k
        rw [huniq k]
        change (NilpotentJetAlgebra.constantStarAlgHom ℂ (x.coeff 0) :
          NilpotentJetAlgebra m₀ B).coeff 0 = x.coeff 0
        simp [NilpotentJetAlgebra.constantStarAlgHom]
      map_mul' := fwd0.map_mul'
      map_add' := fwd0.map_add'
      map_star' := fwd0.map_star'
      map_smul' := fwd0.toAlgHom.toLinearMap.map_smul' }
  have hjCont : Continuous jEquiv := by
    rw [NilpotentJetAlgebra.isInducing_coeff.continuous_iff]
    refine continuous_pi fun k ↦ ?_
    rw [huniq k]
    simpa [jEquiv, fwd0, NilpotentJetAlgebra.constantStarAlgHom] using continuous_id'
  have hjSymmCont : Continuous jEquiv.symm :=
    (continuous_apply (0 : JetMultiIndex m₀)).comp NilpotentJetAlgebra.isInducing_coeff.continuous
  exact ⟨0, m₀, B, hB, e.trans jEquiv, hjCont.comp he, hesymm.comp hjSymmCont⟩

end BundledCategoriesAndTestClasses

end Stereotype
