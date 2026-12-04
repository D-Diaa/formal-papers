module

public import PaperLib.AlgebraicTopology.Operad.Stabilization
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Basic
public import TauCeti.Topology.Covering.AssociatedBundle
public import TauCeti.Topology.VectorBundle.FiniteRank.Complement
public import TauCeti.Topology.VectorBundle.FiniteRank.Monoidal
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback

/-!
# Point-Indexed Associated Finite-Rank Vector Bundles, Equivariant Pullbacks, and Real Restriction

This module bridges quotient-covering associated vector bundles (`IsQuotientCoveringMap`) to the
symmetric monoidal preadditive category `TauCeti.FiniteRankBundleCore 𝕜 B` of point-indexed
finite-rank vector-bundle cores, and develops the categorical, equivariant, and real-restriction
constructions needed across algebraic topology and configuration-space bundle theory:

1. **Point-indexed associated finite-rank bundles (`IsQuotientCoveringMap`)**:
   - `IsQuotientCoveringMap.associatedFiniteRankBundle`: presents $E \times_G \mathbb{K}^n \to B$
     as an object of `TauCeti.FiniteRankBundleCore 𝕜 B` of rank $n$, whose chart at $b \in B$ is
     indexed by `Function.surjInv hp.surjective b`, together with the total-space homeomorphism
     `IsQuotientCoveringMap.associatedFiniteRankBundleHomeomorph`.
   - Functoriality under $G$-intertwining operators (`associatedFiniteRankBundleMap`,
     `associatedFiniteRankBundleIso`), trivial-representation isomorphism
     `associatedFiniteRankBundleOneIso`, block-diagonal direct-sum representation
     `Bundle.repDirectSum` and Whitney-sum isomorphism `associatedFiniteRankBundleWhitneyIso`,
     Kronecker representation `Bundle.repTensor` and tensor isomorphism
     `associatedFiniteRankBundleTensorIso`, and character line bundles
     `characterFiniteRankBundle`.
2. **Equivariant covering pullback**
   (`IsQuotientCoveringMap.associatedFiniteRankBundlePullbackIso`):
   - Given quotient coverings $p_1 : E_1 \to B_1$ (group $G_1$) and $p_2 : E_2 \to B_2$ (group
     $G_2$), a group homomorphism $\varphi : G_1 \to G_2$, and continuous maps $f_E : E_1 \to E_2$,
     $f_B : B_1 \to B_2$ with $p_2 \circ f_E = f_B \circ p_1$ and $f_E(g \cdot y) = \varphi(g) \cdot
     f_E(y)$, constructs the natural bundle isomorphism
     $f_B^*(E_2 \times_{G_2} \mathbb{K}^n) \cong E_1 \times_{G_1} \varphi^*\mathbb{K}^n$.
3. **Real projective tautological line bundle**
   (`TauCeti.RealProjectiveSpace.tautologicalLineCore`):
   - Defines $\gamma_n^1$ on $\mathbb{R}\mathrm{P}^n$ via `isQuotientCoveringMap_mk n` and the sign
     character $\mathbb{Z}^\times \to \mathbb{R}^\times$, constructs the equatorial inclusions
     `RealProjectiveSpace.inclLe` ($m \le n$), proves the pullback isomorphism
     `tautologicalLineCorePullbackInclLeIso` ($\mathrm{incl}_{m,n}^* \gamma_n^1 \cong \gamma_m^1$),
     and proves tensor-square triviality
     $\gamma_n^1 \otimes \gamma_n^1 \cong \underline{\mathbb{R}}$.
4. **Iterated & external sums/tensors, bundle inverses, and real restriction**:
   - `FiniteRankBundleCore.iteratedWhitneySum`, `externalWhitneySum`, `externalTensor`,
     `AdmitsInverseOfRank`, and real restriction `restrictReal : FiniteRankBundleCore ℂ B →
     FiniteRankBundleCore ℝ B` (doubling rank from $n$ to $n + n$), together with complexification
     `Bundle.complexifyRep` and the splitting isomorphism
     `(hp.associatedFiniteRankBundle (Bundle.complexifyRep ρ)).restrictReal ≅
       whitneySum (hp.associatedFiniteRankBundle ρ) (hp.associatedFiniteRankBundle ρ)`.

## Main declarations

- `IsQuotientCoveringMap.associatedFiniteRankBundle`
- `IsQuotientCoveringMap.associatedFiniteRankBundleHomeomorph`
- `IsQuotientCoveringMap.associatedFiniteRankBundleMap`
- `IsQuotientCoveringMap.associatedFiniteRankBundleIso`
- `IsQuotientCoveringMap.associatedFiniteRankBundleOneIso`
- `Bundle.repDirectSum`, `IsQuotientCoveringMap.associatedFiniteRankBundleWhitneyIso`
- `Bundle.repTensor`, `IsQuotientCoveringMap.associatedFiniteRankBundleTensorIso`
- `Bundle.characterRep`, `IsQuotientCoveringMap.characterFiniteRankBundle`
- `IsQuotientCoveringMap.associatedFiniteRankBundlePullbackIso`
- `TauCeti.RealProjectiveSpace.tautologicalLineCore`
- `TauCeti.RealProjectiveSpace.inclLe`
- `TauCeti.RealProjectiveSpace.tautologicalLineCorePullbackInclLeIso`
- `TauCeti.RealProjectiveSpace.tautologicalLineCoreTensorSelfIso`
- `TauCeti.FiniteRankBundleCore.iteratedWhitneySum`
- `TauCeti.FiniteRankBundleCore.externalWhitneySum`
- `TauCeti.FiniteRankBundleCore.externalTensor`
- `TauCeti.FiniteRankBundleCore.AdmitsInverseOfRank`
- `TauCeti.FiniteRankBundleCore.restrictReal`
- `Bundle.complexifyRep`
- `IsQuotientCoveringMap.associatedFiniteRankBundleComplexifyRestrictRealIso`
-/

@[expose] public section

open Bundle CategoryTheory CategoryTheory.Limits Filter Set Topology VectorBundleCore

/-! ### 1. Representation Combinators on Finite Coordinate Spaces -/

namespace Bundle

section RepresentationCombinators

variable {G 𝕜 : Type*} [Group G] [NontriviallyNormedField 𝕜]

/-- Block-diagonal direct sum $\rho_1 \oplus \rho_2$ of two representations on `Fin n₁ → 𝕜` and
`Fin n₂ → 𝕜`, conjugated into `Fin (n₁ + n₂) → 𝕜` via `TauCeti.splitCoords`. -/
def repDirectSum {n₁ n₂ : ℕ}
    (ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ)
    (ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ) :
    G →* ((Fin (n₁ + n₂) → 𝕜) →L[𝕜] (Fin (n₁ + n₂) → 𝕜))ˣ where
  toFun g :=
    { val := (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).symm.toContinuousLinearMap.comp
        (((ρ₁ g).val.prodMap (ρ₂ g).val).comp
          (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).toContinuousLinearMap)
      inv := (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).symm.toContinuousLinearMap.comp
        ((((ρ₁ g)⁻¹).val.prodMap ((ρ₂ g)⁻¹).val).comp
          (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).toContinuousLinearMap)
      val_inv := by
        ext v : 1
        apply (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).injective
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearMap.coe_prodMap', Prod.map_apply']
        have h1 : (ρ₁ g).val (((ρ₁ g)⁻¹).val (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).1) =
            (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).1 :=
          congrArg (fun T : (Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜) ↦ T _)
            (congrArg Units.val (mul_inv_cancel (ρ₁ g)))
        have h2 : (ρ₂ g).val (((ρ₂ g)⁻¹).val (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).2) =
            (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).2 :=
          congrArg (fun T : (Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜) ↦ T _)
            (congrArg Units.val (mul_inv_cancel (ρ₂ g)))
        exact Prod.ext h1 h2
      inv_val := by
        ext v : 1
        apply (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).injective
        simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
          ContinuousLinearMap.coe_prodMap', Prod.map_apply']
        have h1 : ((ρ₁ g)⁻¹).val ((ρ₁ g).val (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).1) =
            (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).1 :=
          congrArg (fun T : (Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜) ↦ T _)
            (congrArg Units.val (inv_mul_cancel (ρ₁ g)))
        have h2 : ((ρ₂ g)⁻¹).val ((ρ₂ g).val (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).2) =
            (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂ v).2 :=
          congrArg (fun T : (Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜) ↦ T _)
            (congrArg Units.val (inv_mul_cancel (ρ₂ g)))
        exact Prod.ext h1 h2 }
  map_one' := by
    apply Units.ext
    ext v : 1
    apply (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).injective
    simp
  map_mul' g h := by
    apply Units.ext
    ext v : 1
    apply (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).injective
    simp [map_mul, Units.val_mul]

@[simp, grind =] lemma val_repDirectSum {n₁ n₂ : ℕ}
    (ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ)
    (ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ) (g : G) :
    (repDirectSum ρ₁ ρ₂ g).val =
      (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).symm.toContinuousLinearMap.comp
        (((ρ₁ g).val.prodMap (ρ₂ g).val).comp
          (TauCeti.splitCoords (𝕜 := 𝕜) n₁ n₂).toContinuousLinearMap) := rfl

/-- Kronecker tensor product $\rho_1 \otimes \rho_2$ of two representations on `Fin n₁ → 𝕜` and
`Fin n₂ → 𝕜`, acting on `Fin (n₁ * n₂) → 𝕜`. -/
def repTensor {n₁ n₂ : ℕ}
    (ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ)
    (ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ) :
    G →* ((Fin (n₁ * n₂) → 𝕜) →L[𝕜] (Fin (n₁ * n₂) → 𝕜))ˣ where
  toFun g :=
    { val := (ρ₁ g).val.kronecker (ρ₂ g).val
      inv := ((ρ₁ g)⁻¹).val.kronecker ((ρ₂ g)⁻¹).val
      val_inv := by
        change ((ρ₁ g).val.kronecker (ρ₂ g).val).comp
          (((ρ₁ g)⁻¹).val.kronecker ((ρ₂ g)⁻¹).val) = ContinuousLinearMap.id 𝕜 _
        rw [ContinuousLinearMap.kronecker_comp_kronecker]
        have h1 : (ρ₁ g).val.comp ((ρ₁ g)⁻¹).val = ContinuousLinearMap.id 𝕜 _ :=
          congrArg Units.val (mul_inv_cancel (ρ₁ g))
        have h2 : (ρ₂ g).val.comp ((ρ₂ g)⁻¹).val = ContinuousLinearMap.id 𝕜 _ :=
          congrArg Units.val (mul_inv_cancel (ρ₂ g))
        rw [h1, h2, ContinuousLinearMap.id_kronecker_id]
      inv_val := by
        change (((ρ₁ g)⁻¹).val.kronecker ((ρ₂ g)⁻¹).val).comp
          ((ρ₁ g).val.kronecker (ρ₂ g).val) = ContinuousLinearMap.id 𝕜 _
        rw [ContinuousLinearMap.kronecker_comp_kronecker]
        have h1 : ((ρ₁ g)⁻¹).val.comp (ρ₁ g).val = ContinuousLinearMap.id 𝕜 _ :=
          congrArg Units.val (inv_mul_cancel (ρ₁ g))
        have h2 : ((ρ₂ g)⁻¹).val.comp (ρ₂ g).val = ContinuousLinearMap.id 𝕜 _ :=
          congrArg Units.val (inv_mul_cancel (ρ₂ g))
        rw [h1, h2, ContinuousLinearMap.id_kronecker_id] }
  map_one' := by
    apply Units.ext
    change (ρ₁ 1).val.kronecker (ρ₂ 1).val = ContinuousLinearMap.id 𝕜 _
    rw [map_one, map_one, Units.val_one, Units.val_one]
    exact ContinuousLinearMap.id_kronecker_id
  map_mul' g h := by
    apply Units.ext
    change (ρ₁ (g * h)).val.kronecker (ρ₂ (g * h)).val =
      ((ρ₁ g).val.kronecker (ρ₂ g).val).comp ((ρ₁ h).val.kronecker (ρ₂ h).val)
    rw [ContinuousLinearMap.kronecker_comp_kronecker, map_mul, map_mul]
    rfl

@[simp, grind =] lemma val_repTensor {n₁ n₂ : ℕ}
    (ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ)
    (ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ) (g : G) :
    (repTensor ρ₁ ρ₂ g).val = (ρ₁ g).val.kronecker (ρ₂ g).val := rfl

/-- One-dimensional representation on `Fin 1 → 𝕜` induced by scalar multiplication via a character
`χ : G →* 𝕜ˣ`. -/
def characterRep (χ : G →* 𝕜ˣ) : G →* ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))ˣ where
  toFun g :=
    { val := (χ g : 𝕜) • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)
      inv := ((χ g)⁻¹ : 𝕜ˣ).val • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜)
      val_inv := by ext v i; simp
      inv_val := by ext v i; simp }
  map_one' := by ext v i; simp
  map_mul' g h := by
    apply Units.ext
    ext v i
    simp only [map_mul, Units.val_mul, mul_apply_eq_comp,
      smul_apply, ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
    ring

@[simp, grind =] lemma val_characterRep (χ : G →* 𝕜ˣ) (g : G) :
    (characterRep χ g).val = (χ g : 𝕜) • ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) := rfl

@[simp] theorem characterRep_one :
    characterRep (1 : G →* 𝕜ˣ) = (1 : G →* ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))ˣ) := by
  ext g v i; simp

@[simp] theorem characterRep_comp {H : Type*} [Group H] (χ : G →* 𝕜ˣ) (φ : H →* G) :
    (characterRep χ).comp φ = characterRep (χ.comp φ) := rfl

end RepresentationCombinators

end Bundle

/-! ### 2. Point-Indexed Associated Finite-Rank Vector Bundles -/

namespace IsQuotientCoveringMap

section AssociatedFiniteRank

variable {E B G 𝕜 : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
  [NontriviallyNormedField 𝕜] {p : E → B} (hp : IsQuotientCoveringMap p G)

/-- Point-indexed finite-rank vector bundle $E \times_G \mathbb{K}^n \to B$ associated with a
representation $\rho : G \to \mathrm{GL}(\mathbb{K}^n)$ of the deck group of a quotient covering
`hp : IsQuotientCoveringMap p G`. -/
@[implicit_reducible]
noncomputable def associatedFiniteRankBundle {n : ℕ}
    (ρ : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ) : TauCeti.FiniteRankBundleCore 𝕜 B where
  rank := n
  core :=
    { baseSet := fun b ↦
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective b)).source
      isOpen_baseSet := fun b ↦
        (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective b)).open_source
      indexAt := id
      mem_baseSet_at := fun x ↦ by
        simpa only [id_eq, Function.surjInv_eq hp.surjective x] using
          hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
            (x := Function.surjInv hp.surjective x)
      coordChange := fun b b' x ↦
        (ρ (hp.deckChange (Function.surjInv hp.surjective b)
          (Function.surjInv hp.surjective b') x)).val
      coordChange_self := fun b x hx v ↦ by
        rw [hp.deckChange_self hx, map_one, Units.val_one]; rfl
      continuousOn_coordChange := fun b b' x hx ↦
        ((continuousAt_const (y := (ρ (hp.deckChange (Function.surjInv hp.surjective b)
            (Function.surjInv hp.surjective b') x)).val)).congr (by
          filter_upwards [hp.eventually_deckChange_eq hx] with x' hx'
          rw [hx'])).continuousWithinAt
      coordChange_comp := fun b b' b'' x hx v ↦ by
        rw [← hp.deckChange_mul_deckChange hx, map_mul, Units.val_mul]; rfl }
  indexAt_eq := fun _ ↦ rfl

@[simp, grind =] theorem rank_associatedFiniteRankBundle {n : ℕ}
    (ρ : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ) :
    (hp.associatedFiniteRankBundle ρ).rank = n := rfl

@[grind =] theorem baseSet_associatedFiniteRankBundle {n : ℕ}
    (ρ : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ) (b : B) :
    (hp.associatedFiniteRankBundle ρ).core.baseSet b =
      (hp.isLocalHomeomorph.localInverseAt (Function.surjInv hp.surjective b)).source := rfl

@[simp, grind =] theorem coordChange_associatedFiniteRankBundle {n : ℕ}
    (ρ : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ) (b b' x : B) :
    (hp.associatedFiniteRankBundle ρ).core.coordChange b b' x =
      (ρ (hp.deckChange (Function.surjInv hp.surjective b)
        (Function.surjInv hp.surjective b') x)).val := rfl

/-- Total-space homeomorphism identifying `(hp.associatedFiniteRankBundle ρ).core.TotalSpace`
with `(hp.associatedCore ρ).TotalSpace` over the identity of `B`. -/
noncomputable def associatedFiniteRankBundleHomeomorph {n : ℕ}
    (ρ : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ) :
    (hp.associatedFiniteRankBundle ρ).core.TotalSpace ≃ₜ (hp.associatedCore ρ).TotalSpace where
  toFun q := ⟨q.proj, q.2⟩
  invFun q := ⟨q.proj, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(hp.associatedFiniteRankBundle ρ).core.continuous_proj.continuousAt, ?_⟩
    have hq := (hp.associatedFiniteRankBundle ρ).core.mem_source_at q.proj q.2
    let tr := (hp.associatedFiniteRankBundle ρ).core.localTrivAt q.proj
    have hc := (tr.continuousOn.continuousAt (tr.open_source.mem_nhds hq)).snd
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    change (((hp.associatedCore ρ).localTrivAt q.proj) ⟨x.proj, x.2⟩).2 = (tr x).2
    simp only [tr, VectorBundleCore.localTrivAt, VectorBundleCore.localTriv_apply,
      hp.associatedCore_indexAt, hp.associatedCore_coordChange,
      coordChange_associatedFiniteRankBundle]
    rfl
  continuous_invFun := by
    refine continuous_iff_continuousAt.2 fun q ↦ ?_
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨(hp.associatedCore ρ).continuous_proj.continuousAt, ?_⟩
    have hq := (hp.associatedCore ρ).mem_source_at q.proj q.2
    let tr := (hp.associatedCore ρ).localTrivAt q.proj
    have hc := (tr.continuousOn.continuousAt (tr.open_source.mem_nhds hq)).snd
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    change (((hp.associatedFiniteRankBundle ρ).core.localTrivAt q.proj) ⟨x.proj, x.2⟩).2 =
      (tr x).2
    simp only [tr, VectorBundleCore.localTrivAt, VectorBundleCore.localTriv_apply,
      hp.associatedCore_indexAt, hp.associatedCore_coordChange,
      coordChange_associatedFiniteRankBundle]
    rfl

@[simp] theorem associatedFiniteRankBundleHomeomorph_proj {n : ℕ}
    (ρ : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ)
    (q : (hp.associatedFiniteRankBundle ρ).core.TotalSpace) :
    (hp.associatedFiniteRankBundleHomeomorph ρ q).proj = q.proj := rfl

/-- Bundle morphism `hp.associatedFiniteRankBundle ρ₁ ⟶ hp.associatedFiniteRankBundle ρ₂`
induced by a $G$-intertwining continuous linear map `T`. -/
noncomputable def associatedFiniteRankBundleMap {n₁ n₂ : ℕ}
    {ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ}
    {ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ}
    (T : (Fin n₁ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))
    (hT : ∀ g : G, T.comp (ρ₁ g).val = (ρ₂ g).val.comp T) :
    hp.associatedFiniteRankBundle ρ₁ ⟶ hp.associatedFiniteRankBundle ρ₂ :=
  TauCeti.FiniteRankBundleCore.constHom (fun _ ↦ Subset.rfl) T
    (fun b b' x _ _ ↦ hT (hp.deckChange (Function.surjInv hp.surjective b)
      (Function.surjInv hp.surjective b') x))

@[simp] theorem fiberMap_associatedFiniteRankBundleMap {n₁ n₂ : ℕ}
    {ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ}
    {ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ}
    (T : (Fin n₁ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))
    (hT : ∀ g : G, T.comp (ρ₁ g).val = (ρ₂ g).val.comp T) (x : B) :
    (hp.associatedFiniteRankBundleMap T hT).fiberMap x = T :=
  TauCeti.FiniteRankBundleCore.fiberMap_constHom
    (A := hp.associatedFiniteRankBundle ρ₁) (D := hp.associatedFiniteRankBundle ρ₂) _ T _ x

/-- Bundle isomorphism `hp.associatedFiniteRankBundle ρ₁ ≅ hp.associatedFiniteRankBundle ρ₂`
induced by a $G$-intertwining continuous linear equivalence `e`. -/
noncomputable def associatedFiniteRankBundleIso {n₁ n₂ : ℕ}
    {ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ}
    {ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ}
    (e : (Fin n₁ → 𝕜) ≃L[𝕜] (Fin n₂ → 𝕜))
    (he : ∀ g : G, e.toContinuousLinearMap.comp (ρ₁ g).val =
      (ρ₂ g).val.comp e.toContinuousLinearMap) :
    hp.associatedFiniteRankBundle ρ₁ ≅ hp.associatedFiniteRankBundle ρ₂ :=
  TauCeti.FiniteRankBundleCore.constIso (fun _ ↦ rfl) e
    (fun b b' x _ _ ↦ he (hp.deckChange (Function.surjInv hp.surjective b)
      (Function.surjInv hp.surjective b') x))

@[simp] theorem fiberMap_associatedFiniteRankBundleIso_hom {n₁ n₂ : ℕ}
    {ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ}
    {ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ}
    (e : (Fin n₁ → 𝕜) ≃L[𝕜] (Fin n₂ → 𝕜))
    (he : ∀ g : G, e.toContinuousLinearMap.comp (ρ₁ g).val =
      (ρ₂ g).val.comp e.toContinuousLinearMap) (x : B) :
    (hp.associatedFiniteRankBundleIso e he).hom.fiberMap x = e.toContinuousLinearMap :=
  TauCeti.FiniteRankBundleCore.fiberMap_constIso_hom
    (A := hp.associatedFiniteRankBundle ρ₁) (D := hp.associatedFiniteRankBundle ρ₂) _ e _ x

/-- The associated bundle of the trivial representation `1` is isomorphic to the trivial rank-`n`
bundle `FiniteRankBundleCore.trivial 𝕜 B n`. -/
noncomputable def associatedFiniteRankBundleOneIso (n : ℕ) :
    hp.associatedFiniteRankBundle (1 : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ) ≅
      TauCeti.FiniteRankBundleCore.trivial 𝕜 B n := by
  let E1 := hp.associatedFiniteRankBundle (1 : G →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ)
  let T0 := TauCeti.FiniteRankBundleCore.trivial 𝕜 B n
  exact
    { hom :=
        { operator := fun i j ↦ ContinuousMap.const ↥(E1.core.baseSet i ∩ T0.core.baseSet j)
            (ContinuousLinearMap.id 𝕜 (Fin n → 𝕜))
          compatible := fun _ _ _ _ _ _ _ _ _ _ ↦ by
            dsimp +instances only [E1, T0, TauCeti.FiniteRankBundleCore.trivial,
              associatedFiniteRankBundle]
            simp [ContinuousLinearMap.one_def] }
      inv :=
        { operator := fun i j ↦ ContinuousMap.const ↥(T0.core.baseSet i ∩ E1.core.baseSet j)
            (ContinuousLinearMap.id 𝕜 (Fin n → 𝕜))
          compatible := fun _ _ _ _ _ _ _ _ _ _ ↦ by
            dsimp +instances only [E1, T0, TauCeti.FiniteRankBundleCore.trivial,
              associatedFiniteRankBundle]
            simp [ContinuousLinearMap.one_def] }
      hom_inv_id := TauCeti.FiniteRankBundleCore.hom_ext fun x ↦ by
        rw [TauCeti.FiniteRankBundleCore.fiberMap_comp,
          TauCeti.FiniteRankBundleCore.fiberMap_id,
          CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def]
        dsimp +instances only [E1, T0, TauCeti.FiniteRankBundleCore.trivial]
        exact ContinuousLinearMap.id_comp _
      inv_hom_id := TauCeti.FiniteRankBundleCore.hom_ext fun x ↦ by
        rw [TauCeti.FiniteRankBundleCore.fiberMap_comp,
          TauCeti.FiniteRankBundleCore.fiberMap_id,
          CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def]
        dsimp +instances only [E1, T0, TauCeti.FiniteRankBundleCore.trivial]
        exact ContinuousLinearMap.id_comp _ }

/-- Canonical isomorphism identifying the associated bundle of `Bundle.repDirectSum ρ₁ ρ₂` with
the Whitney sum of the associated bundles of `ρ₁` and `ρ₂`. -/
noncomputable def associatedFiniteRankBundleWhitneyIso {n₁ n₂ : ℕ}
    (ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ)
    (ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ) :
    hp.associatedFiniteRankBundle (Bundle.repDirectSum ρ₁ ρ₂) ≅
      TauCeti.FiniteRankBundleCore.whitneySum (hp.associatedFiniteRankBundle ρ₁)
        (hp.associatedFiniteRankBundle ρ₂) :=
  TauCeti.FiniteRankBundleCore.constIso (fun _ ↦ (Set.inter_self _).symm)
    (ContinuousLinearEquiv.refl 𝕜 (Fin (n₁ + n₂) → 𝕜))
    (fun _ _ _ _ _ ↦ by
      dsimp +instances only [TauCeti.FiniteRankBundleCore.whitneySum, associatedFiniteRankBundle]
      rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]
      rfl)

/-- Canonical isomorphism identifying the associated bundle of `Bundle.repTensor ρ₁ ρ₂` with the
tensor product of the associated bundles of `ρ₁` and `ρ₂`. -/
noncomputable def associatedFiniteRankBundleTensorIso {n₁ n₂ : ℕ}
    (ρ₁ : G →* ((Fin n₁ → 𝕜) →L[𝕜] (Fin n₁ → 𝕜))ˣ)
    (ρ₂ : G →* ((Fin n₂ → 𝕜) →L[𝕜] (Fin n₂ → 𝕜))ˣ) :
    hp.associatedFiniteRankBundle (Bundle.repTensor ρ₁ ρ₂) ≅
      TauCeti.FiniteRankBundleCore.tensor (hp.associatedFiniteRankBundle ρ₁)
        (hp.associatedFiniteRankBundle ρ₂) :=
  TauCeti.FiniteRankBundleCore.constIso (fun _ ↦ (Set.inter_self _).symm)
    (ContinuousLinearEquiv.refl 𝕜 (Fin (n₁ * n₂) → 𝕜))
    (fun _ _ _ _ _ ↦ by
      dsimp +instances only [TauCeti.FiniteRankBundleCore.tensor, associatedFiniteRankBundle]
      rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]
      rfl)

/-- Point-indexed rank-$1$ line bundle associated with a character `χ : G →* 𝕜ˣ`. -/
@[implicit_reducible]
noncomputable def characterFiniteRankBundle (χ : G →* 𝕜ˣ) :
    TauCeti.FiniteRankBundleCore 𝕜 B :=
  hp.associatedFiniteRankBundle (Bundle.characterRep χ)

@[simp, grind =] theorem rank_characterFiniteRankBundle (χ : G →* 𝕜ˣ) :
    (hp.characterFiniteRankBundle χ).rank = 1 := rfl

/-- The line bundle associated with the trivial character `1` is trivial. -/
noncomputable def characterFiniteRankBundleOneIso :
    hp.characterFiniteRankBundle (1 : G →* 𝕜ˣ) ≅
      TauCeti.FiniteRankBundleCore.trivial 𝕜 B 1 :=
  (eqToIso (show hp.characterFiniteRankBundle (1 : G →* 𝕜ˣ) =
    hp.associatedFiniteRankBundle (1 : G →* ((Fin 1 → 𝕜) →L[𝕜] (Fin 1 → 𝕜))ˣ) by
      dsimp only [characterFiniteRankBundle]; rw [Bundle.characterRep_one])).trans
    (hp.associatedFiniteRankBundleOneIso 1)

/-- The line bundle of a product character `χ₁ * χ₂` is isomorphic to the tensor product of the
line bundles of `χ₁` and `χ₂`. -/
noncomputable def characterFiniteRankBundleMulIso (χ₁ χ₂ : G →* 𝕜ˣ) :
    hp.characterFiniteRankBundle (χ₁ * χ₂) ≅
      TauCeti.FiniteRankBundleCore.tensor (hp.characterFiniteRankBundle χ₁)
        (hp.characterFiniteRankBundle χ₂) := by
  refine (hp.associatedFiniteRankBundleIso (ContinuousLinearEquiv.refl 𝕜 (Fin 1 → 𝕜)) ?_).trans
    (hp.associatedFiniteRankBundleTensorIso (Bundle.characterRep χ₁) (Bundle.characterRep χ₂))
  intro g
  rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id,
    Bundle.val_characterRep, Bundle.val_repTensor, Bundle.val_characterRep,
    Bundle.val_characterRep, MonoidHom.mul_apply, Units.val_mul,
    ContinuousLinearMap.smul_kronecker, ContinuousLinearMap.kronecker_smul,
    ContinuousLinearMap.id_kronecker_id, smul_smul]

end AssociatedFiniteRank

/-! ### 3. Equivariant Covering Pullback of Associated Finite-Rank Bundles -/

section EquivariantPullback

variable {E₁ B₁ G₁ E₂ B₂ G₂ 𝕜 : Type*}
  [TopologicalSpace E₁] [TopologicalSpace B₁] [Group G₁] [MulAction G₁ E₁]
  [TopologicalSpace E₂] [TopologicalSpace B₂] [Group G₂] [MulAction G₂ E₂]
  [NontriviallyNormedField 𝕜]
  {p₁ : E₁ → B₁} {p₂ : E₂ → B₂}
  (hp₁ : IsQuotientCoveringMap p₁ G₁) (hp₂ : IsQuotientCoveringMap p₂ G₂)

/-- Unique deck transformation in $G_2$ carrying $f_E(\sigma_{1, e_1}(x))$ to
$\sigma_{2, e_2}(f_B(x))$ over their common domain, and $1$ outside. -/
noncomputable def pullbackDeckTransfer (fE : C(E₁, E₂)) (fB : C(B₁, B₂))
    (hf_comm : ∀ y : E₁, p₂ (fE y) = fB (p₁ y)) (e₁ : E₁) (e₂ : E₂) (x : B₁) : G₂ := by
  classical
  exact if hx : x ∈ (hp₁.isLocalHomeomorph.localInverseAt e₁).source ∧
      fB x ∈ (hp₂.isLocalHomeomorph.localInverseAt e₂).source then
    hp₂.fiberEquivGroup
      ⟨fE (hp₁.isLocalHomeomorph.localInverseAt e₁ x),
        show p₂ (fE (hp₁.isLocalHomeomorph.localInverseAt e₁ x)) = fB x by
          rw [hf_comm, hp₁.isLocalHomeomorph.apply_localInverseAt_of_mem hx.1]⟩
      ⟨hp₂.isLocalHomeomorph.localInverseAt e₂ (fB x),
        hp₂.isLocalHomeomorph.apply_localInverseAt_of_mem hx.2⟩
  else 1

theorem pullbackDeckTransfer_eq_iff {fE : C(E₁, E₂)} {fB : C(B₁, B₂)}
    (hf_comm : ∀ y : E₁, p₂ (fE y) = fB (p₁ y)) {e₁ : E₁} {e₂ : E₂} {x : B₁}
    (hx : x ∈ (hp₁.isLocalHomeomorph.localInverseAt e₁).source ∧
      fB x ∈ (hp₂.isLocalHomeomorph.localInverseAt e₂).source) {g : G₂} :
    hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁ e₂ x = g ↔
      g • fE (hp₁.isLocalHomeomorph.localInverseAt e₁ x) =
        hp₂.isLocalHomeomorph.localInverseAt e₂ (fB x) := by
  simp only [pullbackDeckTransfer, hx, and_self, ↓reduceDIte, hp₂.fiberEquivGroup_eq_iff]
  exact eq_comm

theorem pullbackDeckTransfer_smul {fE : C(E₁, E₂)} {fB : C(B₁, B₂)}
    (hf_comm : ∀ y : E₁, p₂ (fE y) = fB (p₁ y)) {e₁ : E₁} {e₂ : E₂} {x : B₁}
    (hx : x ∈ (hp₁.isLocalHomeomorph.localInverseAt e₁).source ∧
      fB x ∈ (hp₂.isLocalHomeomorph.localInverseAt e₂).source) :
    hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁ e₂ x •
        fE (hp₁.isLocalHomeomorph.localInverseAt e₁ x) =
      hp₂.isLocalHomeomorph.localInverseAt e₂ (fB x) :=
  (hp₁.pullbackDeckTransfer_eq_iff hp₂ hf_comm hx).1 rfl

theorem eventually_pullbackDeckTransfer_eq {fE : C(E₁, E₂)} {fB : C(B₁, B₂)}
    (hf_comm : ∀ y : E₁, p₂ (fE y) = fB (p₁ y)) {e₁ : E₁} {e₂ : E₂} {x : B₁}
    (hx : x ∈ (hp₁.isLocalHomeomorph.localInverseAt e₁).source ∧
      fB x ∈ (hp₂.isLocalHomeomorph.localInverseAt e₂).source) :
    ∀ᶠ x' in 𝓝 x, hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁ e₂ x' =
      hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁ e₂ x := by
  have _ := hp₂.toContinuousConstSMul
  set s₁ := hp₁.isLocalHomeomorph.localInverseAt e₁
  set s₂ := hp₂.isLocalHomeomorph.localInverseAt e₂
  set g := hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁ e₂ x
  have hcont : ContinuousAt (fun x' ↦ g • fE (s₁ x')) x :=
    (continuous_const_smul g).continuousAt.comp
      (fE.continuous.continuousAt.comp (s₁.continuousAt hx.1))
  have htarget : s₂.target ∈ 𝓝 (g • fE (s₁ x)) := by
    rw [hp₁.pullbackDeckTransfer_smul hp₂ hf_comm hx]
    exact s₂.open_target.mem_nhds (s₂.map_source hx.2)
  have hs₂_nhds : fB ⁻¹' s₂.source ∈ 𝓝 x :=
    (s₂.open_source.preimage fB.continuous).mem_nhds hx.2
  filter_upwards [s₁.open_source.mem_nhds hx.1, hs₂_nhds, hcont htarget] with x' h₁ h₂ h₃
  refine (hp₁.pullbackDeckTransfer_eq_iff hp₂ hf_comm ⟨h₁, h₂⟩).2
    (hp₂.isLocalHomeomorph.injOn_localInverseAt_target (x := e₂) h₃ (s₂.map_source h₂) ?_)
  rw [hp₂.map_smul, hf_comm, hp₁.isLocalHomeomorph.apply_localInverseAt_of_mem h₁,
    hp₂.isLocalHomeomorph.apply_localInverseAt_of_mem h₂]

theorem pullbackDeckTransfer_cocycle {fE : C(E₁, E₂)} {fB : C(B₁, B₂)} {φ : G₁ →* G₂}
    (hf_comm : ∀ y : E₁, p₂ (fE y) = fB (p₁ y))
    (hf_equiv : ∀ (g : G₁) (y : E₁), fE (g • y) = φ g • fE y)
    {e₁ e₁' : E₁} {e₂ e₂' : E₂} {x : B₁}
    (h₁ : x ∈ (hp₁.isLocalHomeomorph.localInverseAt e₁).source)
    (h₁' : x ∈ (hp₁.isLocalHomeomorph.localInverseAt e₁').source)
    (h₂ : fB x ∈ (hp₂.isLocalHomeomorph.localInverseAt e₂).source)
    (h₂' : fB x ∈ (hp₂.isLocalHomeomorph.localInverseAt e₂').source) :
    hp₂.deckChange e₂ e₂' (fB x) * hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁ e₂ x =
      hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁' e₂' x * φ (hp₁.deckChange e₁ e₁' x) := by
  have hlhs : (hp₂.deckChange e₂ e₂' (fB x) *
      hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁ e₂ x) •
      fE (hp₁.isLocalHomeomorph.localInverseAt e₁ x) =
      hp₂.isLocalHomeomorph.localInverseAt e₂' (fB x) := by
    rw [mul_smul, hp₁.pullbackDeckTransfer_smul hp₂ hf_comm ⟨h₁, h₂⟩,
      hp₂.deckChange_smul_localInverseAt ⟨h₂, h₂'⟩]
  have hrhs : (hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm e₁' e₂' x *
      φ (hp₁.deckChange e₁ e₁' x)) •
      fE (hp₁.isLocalHomeomorph.localInverseAt e₁ x) =
      hp₂.isLocalHomeomorph.localInverseAt e₂' (fB x) := by
    rw [mul_smul, ← hf_equiv, hp₁.deckChange_smul_localInverseAt ⟨h₁, h₁'⟩,
      hp₁.pullbackDeckTransfer_smul hp₂ hf_comm ⟨h₁', h₂'⟩]
  have heq₁ := (hp₁.pullbackDeckTransfer_eq_iff hp₂ hf_comm ⟨h₁, h₂'⟩).2 hlhs
  have heq₂ := (hp₁.pullbackDeckTransfer_eq_iff hp₂ hf_comm ⟨h₁, h₂'⟩).2 hrhs
  exact heq₁.symm.trans heq₂

/-- Natural isomorphism $f_B^*(E_2 \times_{G_2} \mathbb{K}^n) \cong E_1 \times_{G_1}
\varphi^*\mathbb{K}^n$ induced by an equivariant morphism of quotient covering maps
$(f_E, f_B, \varphi)$ satisfying $p_2 \circ f_E = f_B \circ p_1$ and
$f_E(g \cdot y) = \varphi(g) \cdot f_E(y)$. -/
noncomputable def associatedFiniteRankBundlePullbackIso {n : ℕ}
    (fE : C(E₁, E₂)) (fB : C(B₁, B₂)) (φ : G₁ →* G₂)
    (hf_comm : ∀ y : E₁, p₂ (fE y) = fB (p₁ y))
    (hf_equiv : ∀ (g : G₁) (y : E₁), fE (g • y) = φ g • fE y)
    (ρ : G₂ →* ((Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜))ˣ) :
    (hp₂.associatedFiniteRankBundle ρ).pullback fB ≅
      hp₁.associatedFiniteRankBundle (ρ.comp φ) where
  hom :=
    { operator := fun j i ↦
        ⟨fun x ↦ ((ρ (hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm
            (Function.surjInv hp₁.surjective i)
            (Function.surjInv hp₂.surjective (fB j)) x.1))⁻¹).val,
          continuous_iff_continuousAt.2 fun x ↦ by
            refine (continuousAt_const (y := ((ρ (hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm
              (Function.surjInv hp₁.surjective i)
              (Function.surjInv hp₂.surjective (fB j)) x.1))⁻¹).val)).congr ?_
            have hev := continuous_subtype_val.continuousAt.eventually
              (hp₁.eventually_pullbackDeckTransfer_eq hp₂ hf_comm ⟨x.2.2, x.2.1⟩)
            filter_upwards [hev] with x' hx'
            rw [hx']⟩
      compatible := fun j j' i i' x hj hj' hi hi' v ↦ by
        have hcoc := hp₁.pullbackDeckTransfer_cocycle hp₂ hf_comm hf_equiv hi hi' hj hj'
        set d₂ := hp₂.deckChange (Function.surjInv hp₂.surjective (fB j))
          (Function.surjInv hp₂.surjective (fB j')) (fB x)
        set d₁ := hp₁.deckChange (Function.surjInv hp₁.surjective i)
          (Function.surjInv hp₁.surjective i') x
        set t := hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm
          (Function.surjInv hp₁.surjective i) (Function.surjInv hp₂.surjective (fB j)) x
        set t' := hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm
          (Function.surjInv hp₁.surjective i') (Function.surjInv hp₂.surjective (fB j')) x
        have hgrp : φ d₁ * t⁻¹ = t'⁻¹ * d₂ := by
          calc φ d₁ * t⁻¹ = t'⁻¹ * (t' * φ d₁) * t⁻¹ := by group
            _ = t'⁻¹ * (d₂ * t) * t⁻¹ := by rw [← hcoc]
            _ = t'⁻¹ * d₂ := by group
        have hunit := congrArg Units.val (congrArg ρ hgrp)
        simp only [map_mul, map_inv, Units.val_mul] at hunit
        exact congrArg (fun T : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) ↦ T v) hunit }
  inv :=
    { operator := fun i j ↦
        ⟨fun x ↦ (ρ (hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm
            (Function.surjInv hp₁.surjective i)
            (Function.surjInv hp₂.surjective (fB j)) x.1)).val,
          continuous_iff_continuousAt.2 fun x ↦ by
            refine (continuousAt_const (y := (ρ (hp₁.pullbackDeckTransfer hp₂ fE fB hf_comm
              (Function.surjInv hp₁.surjective i)
              (Function.surjInv hp₂.surjective (fB j)) x.1)).val)).congr ?_
            have hev := continuous_subtype_val.continuousAt.eventually
              (hp₁.eventually_pullbackDeckTransfer_eq hp₂ hf_comm ⟨x.2.1, x.2.2⟩)
            filter_upwards [hev] with x' hx'
            rw [hx']⟩
      compatible := fun i i' j j' x hi hi' hj hj' v ↦ by
        have hcoc := hp₁.pullbackDeckTransfer_cocycle hp₂ hf_comm hf_equiv hi hi' hj hj'
        have hunit := congrArg Units.val (congrArg ρ hcoc)
        simp only [map_mul, Units.val_mul] at hunit
        exact congrArg (fun T : (Fin n → 𝕜) →L[𝕜] (Fin n → 𝕜) ↦ T v) hunit }
  hom_inv_id := TauCeti.FiniteRankBundleCore.hom_ext fun x ↦ by
    rw [TauCeti.FiniteRankBundleCore.fiberMap_comp,
      TauCeti.FiniteRankBundleCore.fiberMap_id,
      CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def]
    dsimp only [ContinuousMap.coe_mk, id_eq]
    exact congrArg Units.val (mul_inv_cancel _)
  inv_hom_id := TauCeti.FiniteRankBundleCore.hom_ext fun x ↦ by
    rw [TauCeti.FiniteRankBundleCore.fiberMap_comp,
      TauCeti.FiniteRankBundleCore.fiberMap_id,
      CoordinateHom.fiberMap_def, CoordinateHom.fiberMap_def]
    dsimp only [ContinuousMap.coe_mk, id_eq]
    exact congrArg Units.val (inv_mul_cancel _)

/-- Pullback isomorphism for character line bundles along an equivariant morphism of quotient
covering maps. -/
noncomputable def characterFiniteRankBundlePullbackIso
    (fE : C(E₁, E₂)) (fB : C(B₁, B₂)) (φ : G₁ →* G₂)
    (hf_comm : ∀ y : E₁, p₂ (fE y) = fB (p₁ y))
    (hf_equiv : ∀ (g : G₁) (y : E₁), fE (g • y) = φ g • fE y)
    (χ : G₂ →* 𝕜ˣ) :
    (hp₂.characterFiniteRankBundle χ).pullback fB ≅
      hp₁.characterFiniteRankBundle (χ.comp φ) :=
  hp₁.associatedFiniteRankBundlePullbackIso hp₂ fE fB φ hf_comm hf_equiv (Bundle.characterRep χ)

end EquivariantPullback

end IsQuotientCoveringMap

/-! ### 4. The Tautological Line Bundle on Real Projective Space -/

namespace Bundle

/-- The sign character $\mathbb{Z}^\times \to \mathbb{R}^\times$ sending $\pm 1$ to $\pm 1$. -/
def intUnitsSignChar : ℤˣ →* ℝˣ :=
  Units.map (Int.castRingHom ℝ).toMonoidHom

@[simp, grind =] lemma val_intUnitsSignChar (u : ℤˣ) :
    (intUnitsSignChar u).val = ((u : ℤ) : ℝ) := rfl

@[simp] theorem intUnitsSignChar_mul_self :
    intUnitsSignChar * intUnitsSignChar = (1 : ℤˣ →* ℝˣ) := by
  ext u
  have hu : (u : ℤ) * (u : ℤ) = 1 := congrArg Units.val (Int.units_mul_self u)
  change ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1
  exact_mod_cast hu

end Bundle

namespace TauCeti.RealProjectiveSpace

/-- Canonical tautological real line bundle $\gamma_n^1$ on $\mathbb{R}\mathrm{P}^n$, presented as
the rank-$1$ point-indexed bundle associated with the antipodal quotient covering
$S^n \to \mathbb{R}\mathrm{P}^n$ and the sign character $\mathbb{Z}^\times \to \mathbb{R}^\times$.
-/
@[implicit_reducible]
noncomputable def tautologicalLineCore (n : ℕ) :
    TauCeti.FiniteRankBundleCore ℝ (TauCeti.RealProjectiveSpace n) :=
  (isQuotientCoveringMap_mk n).characterFiniteRankBundle Bundle.intUnitsSignChar

@[simp, grind =] theorem rank_tautologicalLineCore (n : ℕ) :
    (tautologicalLineCore n).rank = 1 := rfl

/-- Equatorial sphere embedding $S^m \to S^n$ for $m \le n$ induced by
`PaperLib.Topology.euclideanLeEmb`. -/
noncomputable def sphereLeMap {m n : ℕ} (h : m ≤ n) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  toFun y := ⟨PaperLib.Topology.euclideanLeEmb (Nat.succ_le_succ h) y.1, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometry.norm_map]
    simpa only [Metric.mem_sphere, dist_zero_right] using y.2⟩
  continuous_toFun :=
    ((PaperLib.Topology.euclideanLeEmb (Nat.succ_le_succ h)).continuous.comp
      continuous_subtype_val).subtype_mk _

@[simp] theorem sphereLeMap_neg {m n : ℕ} (h : m ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphereLeMap h (-y) = -sphereLeMap h y :=
  Subtype.ext (map_neg (PaperLib.Topology.euclideanLeEmb (Nat.succ_le_succ h)) y.1)

@[simp] theorem sphereLeMap_smul {m n : ℕ} (h : m ≤ n) (u : ℤˣ)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphereLeMap h (u • y) = u • sphereLeMap h y := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Sphere.neg_one_smul, Sphere.neg_one_smul, sphereLeMap_neg]

/-- Equatorial inclusion $\mathbb{R}\mathrm{P}^m \to \mathbb{R}\mathrm{P}^n$ for $m \le n$. -/
noncomputable def inclLe {m n : ℕ} (h : m ≤ n) :
    C(TauCeti.RealProjectiveSpace m, TauCeti.RealProjectiveSpace n) where
  toFun := TauCeti.RealProjectiveSpace.lift m (fun y ↦ mk n (sphereLeMap h y))
    (fun y ↦ by rw [sphereLeMap_neg, mk_neg])
  continuous_toFun := continuous_iff_continuousAt.2 fun x ↦
    TauCeti.RealProjectiveSpace.inductionOn m x fun y ↦
      continuousAt_lift m _ (((continuous_mk n).comp (sphereLeMap h).continuous).continuousAt)

@[simp, grind =] theorem inclLe_mk {m n : ℕ} (h : m ≤ n)
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    inclLe h (mk m y) = mk n (sphereLeMap h y) :=
  TauCeti.RealProjectiveSpace.lift_mk m _ _ y

/-- Pulling back the tautological line bundle $\gamma_n^1$ along `inclLe h` ($m \le n$) recovers
$\gamma_m^1$. -/
noncomputable def tautologicalLineCorePullbackInclLeIso {m n : ℕ} (h : m ≤ n) :
    (tautologicalLineCore n).pullback (inclLe h) ≅ tautologicalLineCore m :=
  (isQuotientCoveringMap_mk m).characterFiniteRankBundlePullbackIso (isQuotientCoveringMap_mk n)
    (sphereLeMap h) (inclLe h) (MonoidHom.id ℤˣ)
    (fun y ↦ (inclLe_mk h y).symm) (fun u y ↦ sphereLeMap_smul h u y) Bundle.intUnitsSignChar

/-- The tensor square $\gamma_n^1 \otimes \gamma_n^1$ of the tautological line bundle on
$\mathbb{R}\mathrm{P}^n$ is isomorphic to the trivial real line bundle. -/
noncomputable def tautologicalLineCoreTensorSelfIso (n : ℕ) :
    TauCeti.FiniteRankBundleCore.tensor (tautologicalLineCore n) (tautologicalLineCore n) ≅
      TauCeti.FiniteRankBundleCore.trivial ℝ (TauCeti.RealProjectiveSpace n) 1 :=
  ((isQuotientCoveringMap_mk n).characterFiniteRankBundleMulIso
      Bundle.intUnitsSignChar Bundle.intUnitsSignChar).symm.trans
    ((eqToIso (show (isQuotientCoveringMap_mk n).characterFiniteRankBundle
        (Bundle.intUnitsSignChar * Bundle.intUnitsSignChar) =
        (isQuotientCoveringMap_mk n).characterFiniteRankBundle (1 : ℤˣ →* ℝˣ) by
          rw [Bundle.intUnitsSignChar_mul_self])).trans
      (isQuotientCoveringMap_mk n).characterFiniteRankBundleOneIso)

end TauCeti.RealProjectiveSpace

/-! ### 5. Iterated & External Sums/Tensors, Bundle Inverses, and Real Restriction -/

namespace TauCeti.FiniteRankBundleCore

section IteratedAndExternal

variable {𝕜 B X Y : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]

/-- Iterated Whitney sum $A^{\oplus k}$ (`0 ↦ trivial 𝕜 B 0`, `k + 1 ↦ whitneySum (A^{\oplus k}) A`)
of a point-indexed finite-rank bundle core, of rank `A.rank * k`. -/
@[implicit_reducible]
def iteratedWhitneySum (A : FiniteRankBundleCore 𝕜 B) : ℕ → FiniteRankBundleCore 𝕜 B
  | 0 => trivial 𝕜 B 0
  | k + 1 => whitneySum (iteratedWhitneySum A k) A

@[simp, grind =] theorem iteratedWhitneySum_zero (A : FiniteRankBundleCore 𝕜 B) :
    A.iteratedWhitneySum 0 = trivial 𝕜 B 0 := rfl

@[simp, grind =] theorem iteratedWhitneySum_succ (A : FiniteRankBundleCore 𝕜 B) (k : ℕ) :
    A.iteratedWhitneySum (k + 1) = whitneySum (A.iteratedWhitneySum k) A := rfl

@[simp, grind =] theorem rank_iteratedWhitneySum (A : FiniteRankBundleCore 𝕜 B) :
    ∀ k : ℕ, (A.iteratedWhitneySum k).rank = A.rank * k
  | 0 => rfl
  | k + 1 => by simp [iteratedWhitneySum, rank_iteratedWhitneySum A k, Nat.mul_succ]

@[simp] theorem pullback_iteratedWhitneySum (A : FiniteRankBundleCore 𝕜 Y) (f : C(X, Y)) :
    ∀ k : ℕ, (A.iteratedWhitneySum k).pullback f = (A.pullback f).iteratedWhitneySum k
  | 0 => rfl
  | k + 1 => by simp [iteratedWhitneySum, pullback_iteratedWhitneySum A f k]

/-- External Whitney sum $A \boxplus D = \pi_1^* A \oplus \pi_2^* D$ over $X \times Y$. -/
@[implicit_reducible]
def externalWhitneySum (A : FiniteRankBundleCore 𝕜 X) (D : FiniteRankBundleCore 𝕜 Y) :
    FiniteRankBundleCore 𝕜 (X × Y) :=
  whitneySum (A.pullback ContinuousMap.fst) (D.pullback ContinuousMap.snd)

@[simp, grind =] theorem rank_externalWhitneySum (A : FiniteRankBundleCore 𝕜 X)
    (D : FiniteRankBundleCore 𝕜 Y) :
    (externalWhitneySum A D).rank = A.rank + D.rank := rfl

/-- External tensor product $A \boxtimes D = \pi_1^* A \otimes \pi_2^* D$ on $X \times Y$. -/
@[implicit_reducible]
def externalTensor (A : FiniteRankBundleCore 𝕜 X) (D : FiniteRankBundleCore 𝕜 Y) :
    FiniteRankBundleCore 𝕜 (X × Y) :=
  tensor (A.pullback ContinuousMap.fst) (D.pullback ContinuousMap.snd)

@[simp, grind =] theorem rank_externalTensor (A : FiniteRankBundleCore 𝕜 X)
    (D : FiniteRankBundleCore 𝕜 Y) :
    (externalTensor A D).rank = A.rank * D.rank := rfl

/-- Canonical isomorphism `A ⊞ D ≅ whitneySum A D` identifying the categorical binary biproduct
with the geometric Whitney sum. -/
noncomputable def biprodWhitneyIso (A D : FiniteRankBundleCore 𝕜 B) :
    A ⊞ D ≅ whitneySum A D :=
  (biprod.uniqueUpToIso A D (whitneyBiconeIsBilimit A D)).symm

/-- Functorial isomorphism on `whitneySum` induced by isomorphisms of the two summands. -/
noncomputable def whitneySumMapIso {A₁ A₂ D₁ D₂ : FiniteRankBundleCore 𝕜 B}
    (eA : A₁ ≅ A₂) (eD : D₁ ≅ D₂) :
    whitneySum A₁ D₁ ≅ whitneySum A₂ D₂ :=
  (biprodWhitneyIso A₁ D₁).symm.trans ((biprod.mapIso eA eD).trans (biprodWhitneyIso A₂ D₂))

/-- Associator isomorphism `whitneySum A (whitneySum D C) ≅ whitneySum (whitneySum A D) C`. -/
noncomputable def whitneySumAssocIso (A D C : FiniteRankBundleCore 𝕜 B) :
    whitneySum A (whitneySum D C) ≅ whitneySum (whitneySum A D) C :=
  (biprodWhitneyIso A (whitneySum D C)).symm.trans
    ((biprod.mapIso (Iso.refl A) (biprodWhitneyIso D C).symm).trans
      ((biprod.associator A D C).symm.trans
        ((biprod.mapIso (biprodWhitneyIso A D) (Iso.refl C)).trans
          (biprodWhitneyIso (whitneySum A D) C))))

/-- Canonical isomorphism `whitneySum (trivial 𝕜 B m) (trivial 𝕜 B k) ≅ trivial 𝕜 B (m + k)`. -/
def trivialWhitneySumIso (m k : ℕ) :
    whitneySum (trivial 𝕜 B m) (trivial 𝕜 B k) ≅ trivial 𝕜 B (m + k) :=
  constIso (fun _ ↦ Set.inter_self _) (ContinuousLinearEquiv.refl 𝕜 (Fin (m + k) → 𝕜))
    (fun _ _ _ _ _ ↦ by
      dsimp +instances only [trivial, whitneySum]
      rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]
      apply ContinuousLinearMap.ext
      intro v
      apply (TauCeti.splitCoords (𝕜 := 𝕜) m k).injective
      simp)

/-- A finite-rank bundle `A` admits a complementary inverse bundle of rank `m` if there exists a
rank-`m` bundle `D` over `B` whose Whitney sum `whitneySum A D` is isomorphic to the trivial bundle
`trivial 𝕜 B (A.rank + m)`. -/
def AdmitsInverseOfRank (A : FiniteRankBundleCore 𝕜 B) (m : ℕ) : Prop :=
  ∃ D : FiniteRankBundleCore 𝕜 B, D.rank = m ∧
    Nonempty (whitneySum A D ≅ trivial 𝕜 B (A.rank + m))

lemma admitsInverseOfRank_def (A : FiniteRankBundleCore 𝕜 B) (m : ℕ) :
    A.AdmitsInverseOfRank m ↔ ∃ D : FiniteRankBundleCore 𝕜 B, D.rank = m ∧
      Nonempty (whitneySum A D ≅ trivial 𝕜 B (A.rank + m)) := Iff.rfl

/-- Every trivial bundle admits a complementary inverse bundle of rank $0$. -/
theorem admitsInverseOfRank_zero_trivial (n : ℕ) :
    (trivial 𝕜 B n).AdmitsInverseOfRank 0 :=
  ⟨trivial 𝕜 B 0, rfl, ⟨trivialWhitneySumIso n 0⟩⟩

/-- If `A` admits a complementary inverse of rank `m`, then its pullback along any continuous map
`f : C(X, Y)` also admits a complementary inverse of rank `m`. -/
theorem AdmitsInverseOfRank.pullback {A : FiniteRankBundleCore 𝕜 Y} {m : ℕ}
    (h : A.AdmitsInverseOfRank m) (f : C(X, Y)) : (A.pullback f).AdmitsInverseOfRank m := by
  obtain ⟨D, hDrank, ⟨e⟩⟩ := h
  refine ⟨D.pullback f, by simp [hDrank], ⟨?_⟩⟩
  exact (eqToIso (pullback_whitneySum A D f).symm).trans
    (((pullbackFunctor f).mapIso e).trans (eqToIso (pullback_trivial f (A.rank + m))))

/-- If `A` admits a complementary inverse of rank `m`, then it admits one of rank `m + k` for every
`k : ℕ` (by adding `trivial 𝕜 B k`). -/
theorem AdmitsInverseOfRank.add {A : FiniteRankBundleCore 𝕜 B} {m : ℕ}
    (h : A.AdmitsInverseOfRank m) (k : ℕ) : A.AdmitsInverseOfRank (m + k) := by
  obtain ⟨D, rfl, ⟨e⟩⟩ := h
  refine ⟨whitneySum D (trivial 𝕜 B k), rfl, ⟨?_⟩⟩
  exact (whitneySumAssocIso A D (trivial 𝕜 B k)).trans
    ((whitneySumMapIso e (Iso.refl _)).trans
      ((trivialWhitneySumIso (A.rank + D.rank) k).trans
        (eqToIso (by rw [Nat.add_assoc]))))

/-- Monotonicity of `AdmitsInverseOfRank` in the complementary rank: if `A.AdmitsInverseOfRank m`
and `m ≤ m'`, then `A.AdmitsInverseOfRank m'`. -/
theorem AdmitsInverseOfRank.mono {A : FiniteRankBundleCore 𝕜 B} {m m' : ℕ}
    (h : A.AdmitsInverseOfRank m) (hle : m ≤ m') : A.AdmitsInverseOfRank m' := by
  rw [← Nat.add_sub_of_le hle]
  exact h.add (m' - m)

/-- Any fiberwise injective morphism `j : A ⟶ trivial 𝕜 B N` with `A.rank ≤ N` over `ℝ` or `ℂ`
produces a complementary inverse bundle of rank `N - A.rank` via `orthogonalIso`. -/
theorem admitsInverseOfRank_of_injective_hom_trivial {𝕜' : Type*} [RCLike 𝕜']
    {A : FiniteRankBundleCore 𝕜' B} {N : ℕ} (hle : A.rank ≤ N)
    (j : A ⟶ trivial 𝕜' B N) (hj : ∀ x, Function.Injective (j.fiberMap x)) :
    A.AdmitsInverseOfRank (N - A.rank) := by
  refine ⟨orthogonal j hj, rank_orthogonal j hj, ⟨?_⟩⟩
  exact (biprodWhitneyIso A (orthogonal j hj)).symm.trans
    ((orthogonalIso j hj).trans (eqToIso (by rw [Nat.add_sub_of_le hle])))

end IteratedAndExternal

/-! ### 6. Real Restriction of Complex Bundles and Complexification Splitting -/

section RealRestriction

/-- Canonical continuous `ℝ`-linear equivalence `(Fin n → ℂ) ≃L[ℝ] (Fin (n + n) → ℝ)` splitting a
complex vector into its real-part block and imaginary-part block. -/
noncomputable def complexVecToRealPair (n : ℕ) :
    (Fin n → ℂ) ≃L[ℝ] (Fin (n + n) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (TauCeti.splitCoords (𝕜 := ℝ) n n).symm (fun i ↦ (z i).re, fun i ↦ (z i).im)
      invFun := fun w i ↦
        ⟨(TauCeti.splitCoords (𝕜 := ℝ) n n w).1 i, (TauCeti.splitCoords (𝕜 := ℝ) n n w).2 i⟩
      map_add' := fun z₁ z₂ ↦ by
        apply (TauCeti.splitCoords (𝕜 := ℝ) n n).injective
        simp only [map_add, ContinuousLinearEquiv.apply_symm_apply]
        rfl
      map_smul' := fun r z ↦ by
        apply (TauCeti.splitCoords (𝕜 := ℝ) n n).injective
        simp only [map_smul, ContinuousLinearEquiv.apply_symm_apply, RingHom.id_apply]
        ext i <;> simp
      left_inv := fun z ↦ by
        funext i
        apply Complex.ext <;> simp
      right_inv := fun w ↦ by
        apply (TauCeti.splitCoords (𝕜 := ℝ) n n).injective
        simp }

theorem splitCoords_complexVecToRealPair (n : ℕ) (z : Fin n → ℂ) :
    TauCeti.splitCoords (𝕜 := ℝ) n n (complexVecToRealPair n z) =
      (fun i ↦ (z i).re, fun i ↦ (z i).im) :=
  (TauCeti.splitCoords (𝕜 := ℝ) n n).apply_symm_apply _

@[simp] theorem complexVecToRealPair_symm_apply (n : ℕ) (w : Fin (n + n) → ℝ) (i : Fin n) :
    (complexVecToRealPair n).symm w i =
      ⟨(TauCeti.splitCoords (𝕜 := ℝ) n n w).1 i, (TauCeti.splitCoords (𝕜 := ℝ) n n w).2 i⟩ := rfl

/-- Restriction of scalars from `ℂ` to `ℝ` on `(Fin n → ℂ) →L[ℂ] (Fin m → ℂ)` is continuous. -/
theorem continuous_restrictScalars_real (n m : ℕ) :
    Continuous (ContinuousLinearMap.restrictScalars ℝ :
      ((Fin n → ℂ) →L[ℂ] (Fin m → ℂ)) → ((Fin n → ℂ) →L[ℝ] (Fin m → ℂ))) := by
  have _ : SMulCommClass ℂ ℝ (Fin m → ℂ) :=
    ⟨fun c r v ↦ funext fun i ↦ mul_left_comm c (r : ℂ) (v i)⟩
  exact (ContinuousLinearMap.restrictScalarsIsometry ℂ (Fin n → ℂ) (Fin m → ℂ) ℝ ℝ).continuous

/-- Real restriction of a continuous `ℂ`-linear operator `T : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)` in
concatenated real/imaginary block coordinates `Fin (n + n) → ℝ` and `Fin (m + m) → ℝ`. -/
noncomputable def restrictRealCLM {n m : ℕ} (T : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)) :
    (Fin (n + n) → ℝ) →L[ℝ] (Fin (m + m) → ℝ) :=
  (complexVecToRealPair m).toContinuousLinearMap.comp
    ((T.restrictScalars ℝ).comp (complexVecToRealPair n).symm.toContinuousLinearMap)

@[simp] theorem restrictRealCLM_id (n : ℕ) :
    restrictRealCLM (ContinuousLinearMap.id ℂ (Fin n → ℂ)) =
      ContinuousLinearMap.id ℝ (Fin (n + n) → ℝ) := by
  ext w : 1
  simp [restrictRealCLM]

@[simp] theorem restrictRealCLM_comp {n m k : ℕ}
    (S : (Fin m → ℂ) →L[ℂ] (Fin k → ℂ)) (T : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ)) :
    restrictRealCLM (S.comp T) = (restrictRealCLM S).comp (restrictRealCLM T) := by
  ext w : 1
  simp [restrictRealCLM]

/-- Underlying real rank-`2n` (`A.rank + A.rank`) vector bundle $A_{\mathbb{R}}$ obtained by
forgetting the complex structure on a complex finite-rank bundle core `A`. -/
@[implicit_reducible]
noncomputable def restrictReal {B : Type*} [TopologicalSpace B]
    (A : FiniteRankBundleCore ℂ B) : FiniteRankBundleCore ℝ B where
  rank := A.rank + A.rank
  core :=
    { baseSet := A.core.baseSet
      isOpen_baseSet := A.core.isOpen_baseSet
      indexAt := id
      mem_baseSet_at := fun x ↦ by simpa only [id_eq, A.indexAt_eq] using A.core.mem_baseSet_at x
      coordChange := fun i j x ↦ restrictRealCLM (A.core.coordChange i j x)
      coordChange_self := fun i x hx v ↦ by
        rw [A.core.coordChange_self_eq_id hx, restrictRealCLM_id, ContinuousLinearMap.id_apply]
      continuousOn_coordChange := fun i j ↦
        continuousOn_iff_continuous_domRestrict.2
          ((((continuous_restrictScalars_real A.rank A.rank).comp
            (A.core.continuousOn_coordChange i j).domRestrict).clm_comp_const
              (complexVecToRealPair A.rank).symm.toContinuousLinearMap).const_clm_comp
            (complexVecToRealPair A.rank).toContinuousLinearMap)
      coordChange_comp := fun i j k x hx v ↦ by
        rw [← ContinuousLinearMap.comp_apply, ← restrictRealCLM_comp,
          A.core.coordChange_linear_comp i j k x hx] }
  indexAt_eq := fun _ ↦ rfl

@[simp, grind =] theorem rank_restrictReal {B : Type*} [TopologicalSpace B]
    (A : FiniteRankBundleCore ℂ B) : A.restrictReal.rank = A.rank + A.rank := rfl

@[simp] theorem pullback_restrictReal {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FiniteRankBundleCore ℂ Y) (f : C(X, Y)) :
    A.restrictReal.pullback f = (A.pullback f).restrictReal := rfl

end RealRestriction

end TauCeti.FiniteRankBundleCore

/-! ### 7. Complexification of Real Representations and Associated Bundle Splitting -/

namespace Bundle

section Complexification

/-- Complexification $T_{\mathbb{C}} : \mathbb{C}^n \to \mathbb{C}^m$ of a continuous `ℝ`-linear map
$T : \mathbb{R}^n \to \mathbb{R}^m$, acting separately on real and imaginary parts. -/
noncomputable def complexifyCLM {n m : ℕ} (T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) :
    (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i ↦ ⟨T (fun j ↦ (z j).re) i, T (fun j ↦ (z j).im) i⟩
      map_add' := fun z w ↦ by
        funext i
        apply Complex.ext <;> simp [← Pi.add_def, map_add]
      map_smul' := fun c z ↦ by
        funext i
        apply Complex.ext
        · change T (fun j ↦ (c * z j).re) i = (c * ⟨T (fun j ↦ (z j).re) i,
            T (fun j ↦ (z j).im) i⟩).re
          simp only [Complex.mul_re]
          have hre : (fun j ↦ c.re * (z j).re - c.im * (z j).im) =
              c.re • (fun j ↦ (z j).re) - c.im • (fun j ↦ (z j).im) := rfl
          rw [hre, map_sub, map_smul, map_smul]
          rfl
        · change T (fun j ↦ (c * z j).im) i = (c * ⟨T (fun j ↦ (z j).re) i,
            T (fun j ↦ (z j).im) i⟩).im
          simp only [Complex.mul_im]
          have him : (fun j ↦ c.re * (z j).im + c.im * (z j).re) =
              c.re • (fun j ↦ (z j).im) + c.im • (fun j ↦ (z j).re) := rfl
          rw [him, map_add, map_smul, map_smul]
          rfl }

@[simp] theorem complexifyCLM_apply_re {n m : ℕ} (T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (z : Fin n → ℂ) (i : Fin m) :
    (complexifyCLM T z i).re = T (fun j ↦ (z j).re) i := rfl

@[simp] theorem complexifyCLM_apply_im {n m : ℕ} (T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
    (z : Fin n → ℂ) (i : Fin m) :
    (complexifyCLM T z i).im = T (fun j ↦ (z j).im) i := rfl

@[simp] theorem complexifyCLM_id (n : ℕ) :
    complexifyCLM (ContinuousLinearMap.id ℝ (Fin n → ℝ)) =
      ContinuousLinearMap.id ℂ (Fin n → ℂ) := by
  ext z : 1
  funext i
  apply Complex.ext <;> simp

@[simp] theorem complexifyCLM_comp {n m k : ℕ}
    (S : (Fin m → ℝ) →L[ℝ] (Fin k → ℝ)) (T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) :
    complexifyCLM (S.comp T) = (complexifyCLM S).comp (complexifyCLM T) := by
  ext z : 1
  funext i
  apply Complex.ext <;> simp [ContinuousLinearMap.comp_apply]

@[simp] theorem restrictRealCLM_complexifyCLM {n m : ℕ} (T : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ)) :
    TauCeti.FiniteRankBundleCore.restrictRealCLM (complexifyCLM T) =
      (TauCeti.splitCoords (𝕜 := ℝ) m m).symm.toContinuousLinearMap.comp
        ((T.prodMap T).comp (TauCeti.splitCoords (𝕜 := ℝ) n n).toContinuousLinearMap) := by
  ext w : 1
  apply (TauCeti.splitCoords (𝕜 := ℝ) m m).injective
  rw [TauCeti.FiniteRankBundleCore.restrictRealCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    TauCeti.FiniteRankBundleCore.splitCoords_complexVecToRealPair]
  simp

/-- Complexification $\rho_{\mathbb{C}} : G \to \mathrm{GL}(\mathbb{C}^n)$ of a real representation
$\rho : G \to \mathrm{GL}(\mathbb{R}^n)$. -/
noncomputable def complexifyRep {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ) :
    G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ where
  toFun g :=
    { val := complexifyCLM (ρ g).val
      inv := complexifyCLM ((ρ g)⁻¹).val
      val_inv := by
        change (complexifyCLM (ρ g).val).comp (complexifyCLM ((ρ g)⁻¹).val) = _
        rw [← complexifyCLM_comp, show (ρ g).val.comp ((ρ g)⁻¹).val =
          ContinuousLinearMap.id ℝ _ from congrArg Units.val (mul_inv_cancel (ρ g)),
          complexifyCLM_id]
        exact ContinuousLinearMap.one_def.symm
      inv_val := by
        change (complexifyCLM ((ρ g)⁻¹).val).comp (complexifyCLM (ρ g).val) = _
        rw [← complexifyCLM_comp, show ((ρ g)⁻¹).val.comp (ρ g).val =
          ContinuousLinearMap.id ℝ _ from congrArg Units.val (inv_mul_cancel (ρ g)),
          complexifyCLM_id]
        exact ContinuousLinearMap.one_def.symm }
  map_one' := by
    apply Units.ext
    change complexifyCLM (ρ 1).val = ContinuousLinearMap.id ℂ _
    rw [map_one, Units.val_one, ContinuousLinearMap.one_def, complexifyCLM_id]
  map_mul' g h := by
    apply Units.ext
    change complexifyCLM (ρ (g * h)).val =
      (complexifyCLM (ρ g).val).comp (complexifyCLM (ρ h).val)
    rw [← complexifyCLM_comp, map_mul]
    rfl

@[simp, grind =] lemma val_complexifyRep {G : Type*} [Group G] {n : ℕ}
    (ρ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ) (g : G) :
    (complexifyRep ρ g).val = complexifyCLM (ρ g).val := rfl

end Complexification

end Bundle

namespace IsQuotientCoveringMap

/-- Underlying real bundle isomorphism $(E \times_G (\mathbb{R}^n \otimes_{\mathbb{R}}
\mathbb{C}))_{\mathbb{R}} \cong (E \times_G \mathbb{R}^n) \oplus (E \times_G \mathbb{R}^n)$ for any
real representation $\rho : G \to \mathrm{GL}(\mathbb{R}^n)$ of a quotient covering group $G$. -/
noncomputable def associatedFiniteRankBundleComplexifyRestrictRealIso
    {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
    {p : E → B} (hp : IsQuotientCoveringMap p G) {n : ℕ}
    (ρ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ) :
    (hp.associatedFiniteRankBundle (Bundle.complexifyRep ρ)).restrictReal ≅
      TauCeti.FiniteRankBundleCore.whitneySum (hp.associatedFiniteRankBundle ρ)
        (hp.associatedFiniteRankBundle ρ) :=
  TauCeti.FiniteRankBundleCore.constIso (fun _ ↦ (Set.inter_self _).symm)
    (ContinuousLinearEquiv.refl ℝ (Fin (n + n) → ℝ))
    (fun _ _ _ _ _ ↦ by
      dsimp +instances only [TauCeti.FiniteRankBundleCore.restrictReal,
        TauCeti.FiniteRankBundleCore.whitneySum, associatedFiniteRankBundle]
      rw [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_id]
      exact Bundle.restrictRealCLM_complexifyCLM _)

end IsQuotientCoveringMap
