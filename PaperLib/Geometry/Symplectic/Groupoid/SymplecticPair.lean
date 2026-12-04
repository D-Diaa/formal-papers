module

public import PaperLib.Geometry.Symplectic.Groupoid.CoreInverse
public import PaperLib.Geometry.Symplectic.Groupoid.SymplecticGroupoid
public import TauCeti.Geometry.Symplectic.Manifold.TwistedProd

import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Graph

/-!
# Symplectic Pair Groupoids and Cotangent Zero-Section Transport

Symplectic pair groupoids $\bar M \times M \rightrightarrows M$, telescoping cyclic Lagrangian
embeddings for all $n \in \mathbb{N}$, open diagonal restrictions, and symplectomorphic transport
onto open neighborhoods of the cotangent zero section $Z_{T^\ast M} \subseteq T^\ast M$:

1. **Symplectic pair groupoids**: `SymplecticGroupoid.pairSymplecticForm`
   ($\pi_2^\ast\omega_0 - \pi_1^\ast\omega_0$), telescoping cyclic embeddings
   `SymplecticGroupoid.pairCycleMap` for all $n \in \mathbb{N}$, and
   `SymplecticGroupoid.IsLocalSymplecticGroupoid` instances for `pairLocalGroupoid` and
   `openPairLocalGroupoid`.
2. **Cotangent zero-section neighborhood transport**:
   `SymplecticGroupoid.isLocalSymplecticGroupoid_of_cotangentPairDiffeomorph`, transporting the
   open pair symplectic groupoid along a symplectomorphism $f : V \simeq_m U$ from an open
   neighborhood $V \subseteq T^\ast M$ of the zero section onto an open neighborhood
   $U \subseteq M \times M$ of the diagonal.

## Main declarations

* `SymplecticGroupoid.pairSymplecticForm`, `SymplecticGroupoid.isClosed_pairSymplecticForm`,
  `SymplecticGroupoid.isNondegenerate_pairSymplecticForm`,
  `SymplecticGroupoid.isSymplectic_pairSymplecticForm`.
* `SymplecticGroupoid.pairCycleMap`, `SymplecticGroupoid.range_pairCycleMap`,
  `SymplecticGroupoid.contMDiff_pairCycleMap`,
  `SymplecticGroupoid.mpullback_pairCycleMap_piSymplecticForm`,
  `SymplecticGroupoid.isSmoothEmbedding_pairCycleMap`,
  `SymplecticGroupoid.isLagrangianEmbedding_pairCycleMap`.
* `SymplecticGroupoid.isLocalSymplecticGroupoid_pairLocalGroupoid`,
  `SymplecticGroupoid.openPairCycleParamOpens`, `SymplecticGroupoid.openPairCycleMap`,
  `SymplecticGroupoid.isLocalSymplecticGroupoid_openPairLocalGroupoid`,
  `SymplecticGroupoid.isLocalSymplecticGroupoid_of_cotangentPairDiffeomorph`.
-/

public section

noncomputable section

open Bundle Function Module Set TopologicalSpace Topology
open scoped ContDiff Manifold

namespace SymplecticGroupoid

open TauCeti Manifold

private lemma one_le_smooth : (1 : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

private lemma smooth_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### 1. Symplectic pair two-form and cyclic vertex-pair embeddings -/

section SymplecticPairGroupoid

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]

section PairForm

variable [IsManifold IM ∞ M]

/-- The pair-groupoid symplectic form $\pi_2^\ast \omega_0 - \pi_1^\ast \omega_0$ on
$\bar M \times M = M \times M$. -/
def pairSymplecticForm (ω₀ : SmoothTwoForm IM M) : SmoothTwoForm (IM.prod IM) (M × M) :=
  SmoothForm.mpullback Prod.snd contMDiff_snd ω₀ -
    SmoothForm.mpullback Prod.fst contMDiff_fst ω₀

/-- Definitional unfolding of `SymplecticGroupoid.pairSymplecticForm`. -/
theorem pairSymplecticForm_def (ω₀ : SmoothTwoForm IM M) :
    pairSymplecticForm ω₀ =
      SmoothForm.mpullback Prod.snd contMDiff_snd ω₀ -
        SmoothForm.mpullback Prod.fst contMDiff_fst ω₀ := by
  rfl

/-- `pairSymplecticForm ω₀` is minus `SmoothTwoForm.twistedProd ω₀ ω₀`. -/
theorem pairSymplecticForm_eq_neg_twistedProd (ω₀ : SmoothTwoForm IM M) :
    pairSymplecticForm ω₀ = -SmoothTwoForm.twistedProd ω₀ ω₀ := by
  rw [pairSymplecticForm_def, SmoothTwoForm.twistedProd_def, neg_sub]

/-- If $\omega_0$ is closed on $M$, then `pairSymplecticForm ω₀` is closed on $M \times M$. -/
theorem isClosed_pairSymplecticForm {ω₀ : SmoothTwoForm IM M} (hω : ω₀.IsClosed) :
    (pairSymplecticForm ω₀).IsClosed := by
  rw [pairSymplecticForm_eq_neg_twistedProd]
  exact (SmoothTwoForm.isClosed_twistedProd hω hω).neg

/-- If $\omega_0$ is fiberwise nondegenerate on $M$, then `pairSymplecticForm ω₀` is fiberwise
nondegenerate on $M \times M$. -/
theorem isNondegenerate_pairSymplecticForm {ω₀ : SmoothTwoForm IM M}
    (hω : ω₀.IsNondegenerate) : (pairSymplecticForm ω₀).IsNondegenerate := by
  rw [pairSymplecticForm_eq_neg_twistedProd]
  exact (hω.twistedProd hω).neg

/-- If $\omega_0$ is symplectic on $M$, then `pairSymplecticForm ω₀` is symplectic on
$M \times M$. -/
theorem isSymplectic_pairSymplecticForm {ω₀ : SmoothTwoForm IM M} (hω : ω₀.IsSymplectic) :
    (pairSymplecticForm ω₀).IsSymplectic :=
  ⟨isClosed_pairSymplecticForm hω.isClosed, isNondegenerate_pairSymplecticForm hω.isNondegenerate⟩

end PairForm

/-- The cyclic vertex-pair parametrization $x \mapsto (k \mapsto (x_k, x_{k+1 \bmod n}))$ of
$n$-cycles in `pairLocalGroupoid M`. -/
def pairCycleMap {X : Type*} (n : ℕ) (x : Fin n → X) (k : Fin n) : X × X :=
  (x k, x (cyclicSucc k))

@[simp]
theorem pairCycleMap_apply {X : Type*} (n : ℕ) (x : Fin n → X) (k : Fin n) :
    pairCycleMap n x k = (x k, x (cyclicSucc k)) := by
  rfl

/-- The image of `pairCycleMap n` is the exact $n$-cycle locus of `pairLocalGroupoid X`. -/
theorem range_pairCycleMap {X : Type*} (n : ℕ) :
    range (pairCycleMap (X := X) n) = (pairLocalGroupoid X).nCycleSet n := by
  ext α
  rw [LocalGroupoid.mem_nCycleSet_iff, isNCycle_pairLocalGroupoid_iff]
  simp only [mem_range, funext_iff, pairCycleMap_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, fun k ↦ (hx k).symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, fun k ↦ (hx k).symm⟩⟩

section PairCycles

/-- Smoothness of `pairCycleMap n`. -/
theorem contMDiff_pairCycleMap (IM : ModelWithCorners ℝ EM HM) (n : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) ∞ (pairCycleMap (X := M) n) :=
  contMDiff_pi_iff.2 fun k ↦
    (contMDiff_apply (i := k)).prodMk (contMDiff_apply (i := cyclicSucc k))

variable [IsManifold IM ∞ M]

/-- Pulling `piSymplecticForm n (pairSymplecticForm ω₀)` back along `pairCycleMap n` telescopes to
zero along the cyclic permutation `cyclicSuccEquiv`. -/
theorem mpullback_pairCycleMap_piSymplecticForm (n : ℕ) (ω₀ : SmoothTwoForm IM M) :
    SmoothForm.mpullback (pairCycleMap (X := M) n) (contMDiff_pairCycleMap IM n)
      (piSymplecticForm n (pairSymplecticForm ω₀)) = 0 := by
  rw [piSymplecticForm_def, map_sum]
  simp only [pairSymplecticForm_def, map_sub, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp,
    Finset.sum_sub_distrib]
  have h1 : (∑ k : Fin n, SmoothForm.mpullback
      ((Prod.snd ∘ fun α : Fin n → M × M ↦ α k) ∘ pairCycleMap n)
      ((contMDiff_snd.comp contMDiff_apply).comp (contMDiff_pairCycleMap IM n)) ω₀) =
    ∑ k : Fin n, SmoothForm.mpullback (fun x : Fin n → M ↦ x (cyclicSucc k))
      (contMDiff_apply (i := cyclicSucc k)) ω₀ := rfl
  have h2 : (∑ k : Fin n, SmoothForm.mpullback
      ((Prod.fst ∘ fun α : Fin n → M × M ↦ α k) ∘ pairCycleMap n)
      ((contMDiff_fst.comp contMDiff_apply).comp (contMDiff_pairCycleMap IM n)) ω₀) =
    ∑ k : Fin n, SmoothForm.mpullback (fun x : Fin n → M ↦ x k)
      (contMDiff_apply (i := k)) ω₀ := rfl
  rw [h1, h2]
  have hbij := Equiv.sum_comp cyclicSuccEquiv
    (fun k : Fin n ↦ SmoothForm.mpullback (fun x : Fin n → M ↦ x k) (contMDiff_apply (i := k)) ω₀)
  simpa only [cyclicSuccEquiv_apply, sub_eq_zero] using hbij

/-- `pairCycleMap n` is a smooth embedding for every $n \in \mathbb{N}$. -/
theorem isSmoothEmbedding_pairCycleMap [IM.Boundaryless] [FiniteDimensional ℝ EM] (n : ℕ) :
    Manifold.IsSmoothEmbedding (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) ∞ (pairCycleMap (X := M) n) := by
  let g : (Fin n → M × M) → (Fin n → M) := fun α k ↦ (α k).1
  have hg : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM)
      (ModelWithCorners.pi fun _ : Fin n ↦ IM) ∞ g :=
    contMDiff_pi_iff.2 fun k ↦ contMDiff_fst.comp contMDiff_apply
  have hleft : LeftInverse g (pairCycleMap n) := fun _ ↦ rfl
  have hemb : IsEmbedding (pairCycleMap (X := M) n) :=
    IsEmbedding.of_comp (contMDiff_pairCycleMap IM n).continuous hg.continuous
      (show IsEmbedding (g ∘ pairCycleMap n) from IsEmbedding.id)
  have himm : Manifold.IsImmersion (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) ∞ (pairCycleMap (X := M) n) :=
    (contMDiff_pairCycleMap IM n).isImmersion_of_leftInverse one_le_smooth
      (fun x ↦ (hg (pairCycleMap n x)).mdifferentiableAt smooth_ne_zero) hleft
  exact ⟨himm, hemb⟩

/-- For any symplectic manifold $(M, \omega_0)$ and every $n \in \mathbb{N}$, `pairCycleMap n` is a
smooth Lagrangian embedding into
$((M \times M)^n, (\pi_2^\ast\omega_0 - \pi_1^\ast\omega_0)^{\oplus n})$. -/
theorem isLagrangianEmbedding_pairCycleMap [IM.Boundaryless] [FiniteDimensional ℝ EM]
    {ω₀ : SmoothTwoForm IM M} (hω : ω₀.IsSymplectic) (n : ℕ) :
    (isSymplectic_piSymplecticForm n
      (isSymplectic_pairSymplecticForm hω)).isNondegenerate.IsLagrangianEmbedding
      (ModelWithCorners.pi fun _ : Fin n ↦ IM) (pairCycleMap (X := M) n) := by
  have hiso :
      (isSymplectic_piSymplecticForm n
        (isSymplectic_pairSymplecticForm hω)).isNondegenerate.IsIsotropicMap
        (ModelWithCorners.pi fun _ : Fin n ↦ IM) (pairCycleMap (X := M) n) :=
    (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
      (contMDiff_pairCycleMap IM n)).2 (mpullback_pairCycleMap_piSymplecticForm n ω₀)
  refine hiso.isLagrangianEmbedding_of_finrank (isSmoothEmbedding_pairCycleMap n) ?_
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, finrank_prod]
  ring

end PairCycles

/-! ### 2. Symplectic pair groupoid instances and cotangent zero-section transport -/

section PairInstances

variable [IsManifold IM ∞ M] [IM.Boundaryless] [FiniteDimensional ℝ EM]

omit [FiniteDimensional ℝ EM] in
private lemma isLagrangianEmbedding_pairDiag {ω₀ : SmoothTwoForm IM M} (hω : ω₀.IsSymplectic) :
    (isSymplectic_pairSymplecticForm hω).isNondegenerate.IsLagrangianEmbedding IM
      (fun x : M ↦ (x, x)) := by
  have hsmul : pairSymplecticForm ω₀ = (-1 : ℝ) • SmoothTwoForm.twistedProd ω₀ ω₀ := by
    rw [neg_one_smul, pairSymplecticForm_eq_neg_twistedProd]
  have hdiag := hω.isNondegenerate.isLagrangianEmbedding_diagonal
  have hsm := ((hω.isNondegenerate.twistedProd hω.isNondegenerate).isLagrangianEmbedding_smul_iff
    (J := IM) (f := fun x : M ↦ (x, x)) (-1) (by norm_num)).2 hdiag
  exact ⟨hsm.isImmersion, hsm.isEmbedding, by simpa only [hsmul] using hsm.isLagrangianMap⟩

/-- The global pair groupoid $\bar M \times M \rightrightarrows M$ of a finite-dimensional
boundaryless symplectic manifold $(M, \omega_0)$ is a smooth local symplectic groupoid. -/
theorem isLocalSymplecticGroupoid_pairLocalGroupoid
    {ω₀ : SmoothTwoForm IM M} (hω : ω₀.IsSymplectic) :
    IsLocalSymplecticGroupoid IM (IM.prod IM) (pairLocalGroupoid M) (pairSymplecticForm ω₀) := by
  let hLie := isLocalLieGroupoid_pairLocalGroupoid IM (M := M)
  let hSymp := isSymplectic_pairSymplecticForm hω
  have hUnit : hSymp.isNondegenerate.IsLagrangianEmbedding IM (pairLocalGroupoid M).unit := by
    have hu : (pairLocalGroupoid M).unit = fun x : M ↦ (x, x) := funext pairLocalGroupoid_unit
    rw [hu]
    exact isLagrangianEmbedding_pairDiag hω
  have hInv :
      SmoothForm.mpullback hLie.invRestrict hLie.contMDiff_invRestrict
        (SmoothForm.mpullback (Subtype.val : hLie.invOpens → M × M) contMDiff_subtype_val
          (pairSymplecticForm ω₀)) =
      -SmoothForm.mpullback (Subtype.val : hLie.invOpens → M × M) contMDiff_subtype_val
        (pairSymplecticForm ω₀) := by
    simp only [pairSymplecticForm_def, map_sub, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    have h1 : (Prod.snd ∘ (Subtype.val : hLie.invOpens → M × M)) ∘ hLie.invRestrict =
        Prod.fst ∘ (Subtype.val : hLie.invOpens → M × M) := by
      funext z; simp [IsLocalLieGroupoid.coe_invRestrict]
    have h2 : (Prod.fst ∘ (Subtype.val : hLie.invOpens → M × M)) ∘ hLie.invRestrict =
        Prod.snd ∘ (Subtype.val : hLie.invOpens → M × M) := by
      funext z; simp [IsLocalLieGroupoid.coe_invRestrict]
    simp only [h1, h2, neg_sub]
  refine ⟨hLie, hSymp, hUnit, hInv, fun {n} _ ↦ ?_⟩
  refine ⟨⊤, subset_univ _, ?_⟩
  have hdim : Module.finrank ℝ (Fin n → EM) = n * Module.finrank ℝ EM := by
    simp [Module.finrank_pi_fintype]
  have hrange : range (pairCycleMap (X := M) n) =
      (pairLocalGroupoid M).nCycleSet n ∩ (⊤ : Opens (Fin n → M × M)) := by
    rw [Opens.coe_top, inter_univ, range_pairCycleMap]
  exact isEmbeddedLagrangianSubmanifold_of_range_eq (isLagrangianEmbedding_pairCycleMap hω n)
    hdim hrange

/-- Open parameter domain $\{x : \mathrm{Fin}\,n \to M \mid \forall j\,k,\,(x_j, x_k) \in U\}$ for
$n$-cycles of `openPairLocalGroupoid U hdiag` inside `openPairCycleAmbient U n`. -/
def openPairCycleParamOpens (U : Opens (M × M)) (n : ℕ) : Opens (Fin n → M) where
  carrier := {x : Fin n → M | ∀ j k : Fin n, (x j, x k) ∈ U}
  is_open' := by
    have heq : {x : Fin n → M | ∀ j k : Fin n, (x j, x k) ∈ U} =
        ⋂ (j : Fin n) (k : Fin n), (fun x : Fin n → M ↦ (x j, x k)) ⁻¹' (U : Set (M × M)) := by
      ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦
      U.isOpen.preimage ((continuous_apply j).prodMk (continuous_apply k))

/-- Restricted cyclic vertex-pair parametrization `openPairCycleParamOpens U n → Fin n → U`. -/
def openPairCycleMap (U : Opens (M × M)) (n : ℕ)
    (x : openPairCycleParamOpens U n) (k : Fin n) : U :=
  ⟨(x.1 k, x.1 (cyclicSucc k)), x.2 k (cyclicSucc k)⟩

/-- For any open neighborhood $U \subseteq M \times M$ of the diagonal of a finite-dimensional
boundaryless symplectic manifold $(M, \omega_0)$, `openPairLocalGroupoid U hdiag` is a smooth local
symplectic groupoid. -/
theorem isLocalSymplecticGroupoid_openPairLocalGroupoid
    {ω₀ : SmoothTwoForm IM M} (hω : ω₀.IsSymplectic)
    (U : Opens (M × M)) (hdiag : ∀ x : M, (x, x) ∈ U) :
    IsLocalSymplecticGroupoid (S := U) IM (IM.prod IM)
      (openPairLocalGroupoid (U : Set (M × M)) hdiag)
      (SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtype_val
        (pairSymplecticForm ω₀)) := by
  let G : LocalGroupoid M U := openPairLocalGroupoid (U : Set (M × M)) hdiag
  let σU : SmoothTwoForm (IM.prod IM) U :=
    SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtype_val (pairSymplecticForm ω₀)
  let hLie : IsLocalLieGroupoid IM (IM.prod IM) G :=
    isLocalLieGroupoid_openPairLocalGroupoid IM U hdiag
  let hSymp : σU.IsSymplectic := (isSymplectic_pairSymplecticForm hω).mpullback_subtype_val U
  have hUnit : hSymp.isNondegenerate.IsLagrangianEmbedding IM G.unit := by
    have hu : (Subtype.val : U → M × M) ∘ G.unit = fun x : M ↦ (x, x) := by
      funext x; simp [G]
    let hnd := (isSymplectic_pairSymplecticForm hω).isNondegenerate
    refine (hnd.isLagrangianEmbedding_subtype_val_comp_iff (U := U) (g := G.unit)).1 ?_
    rw [hu]
    exact isLagrangianEmbedding_pairDiag hω
  have hInv :
      SmoothForm.mpullback hLie.invRestrict hLie.contMDiff_invRestrict
        (SmoothForm.mpullback (Subtype.val : hLie.invOpens → U) contMDiff_subtype_val σU) =
      -SmoothForm.mpullback (Subtype.val : hLie.invOpens → U) contMDiff_subtype_val σU := by
    dsimp only [σU]
    simp only [pairSymplecticForm_def, map_sub, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    have hswap (z : hLie.invOpens) :
        ((hLie.invRestrict z : U) : M × M) = ((z.1 : U).1.2, (z.1 : U).1.1) := by
      have hz : ((z.1 : U).1.2, (z.1 : U).1.1) ∈ (U : Set (M × M)) := by
        have hz0 : z.1 ∈ G.invDom := hLie.coe_invOpens ▸ (z.2 : z.1 ∈ (hLie.invOpens : Set U))
        rwa [openPairLocalGroupoid_invDom] at hz0
      simpa only [IsLocalLieGroupoid.coe_invRestrict, G] using
        openPairLocalGroupoid_inv_coe_of_mem hdiag hz
    have h1 : (Prod.snd ∘ (Subtype.val : U → M × M)) ∘
        (Subtype.val : hLie.invOpens → U) ∘ hLie.invRestrict =
        (Prod.fst ∘ (Subtype.val : U → M × M)) ∘ (Subtype.val : hLie.invOpens → U) :=
      funext fun z ↦ congrArg Prod.snd (hswap z)
    have h2 : (Prod.fst ∘ (Subtype.val : U → M × M)) ∘
        (Subtype.val : hLie.invOpens → U) ∘ hLie.invRestrict =
        (Prod.snd ∘ (Subtype.val : U → M × M)) ∘ (Subtype.val : hLie.invOpens → U) :=
      funext fun z ↦ congrArg Prod.fst (hswap z)
    simp only [← Function.comp_assoc] at h1 h2 ⊢
    simp only [h1, h2, neg_sub]
  refine ⟨hLie, hSymp, hUnit, hInv, fun {n} _ ↦ ?_⟩
  refine ⟨openPairCycleAmbient U n, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    simp only [openPairLocalGroupoid_unit, SetLike.mem_coe]
    exact unit_diag_mem_openPairCycleAmbient U hdiag n x
  · let V₀ := openPairCycleParamOpens U n
    let ι := openPairCycleMap U n
    have hι_smooth : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ IM)
        (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) ∞ ι := by
      refine contMDiff_pi_iff.2 fun k ↦ (ContMDiff.subtypeVal_comp_iff U _).1 ?_
      exact ((contMDiff_apply (i := k)).comp contMDiff_subtype_val).prodMk
        ((contMDiff_apply (i := cyclicSucc k)).comp contMDiff_subtype_val)
    let incPi : (Fin n → U) → (Fin n → M × M) := Pi.map fun _ ↦ (Subtype.val : U → M × M)
    have hincPi : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM)
        (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) ∞ incPi :=
      ContMDiff.piMap fun _ ↦ contMDiff_subtype_val
    have hcomp_eq : incPi ∘ ι = pairCycleMap n ∘ (Subtype.val : V₀ → Fin n → M) := rfl
    have hamb_emb : Manifold.IsSmoothEmbedding (ModelWithCorners.pi fun _ : Fin n ↦ IM)
        (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) ∞
        (pairCycleMap n ∘ (Subtype.val : V₀ → Fin n → M)) :=
      (isSmoothEmbedding_pairCycleMap n).comp_subtypeVal V₀
    have hι_top_emb : IsEmbedding ι :=
      IsEmbedding.of_comp hι_smooth.continuous hincPi.continuous (hcomp_eq ▸ hamb_emb.isEmbedding)
    have hι_imm : Manifold.IsImmersion (ModelWithCorners.pi fun _ : Fin n ↦ IM)
        (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) ∞ ι := by
      refine hι_smooth.isImmersion_of_injective_mfderiv one_le_smooth fun x ↦ ?_
      have hinj : Injective (mfderiv (ModelWithCorners.pi fun _ : Fin n ↦ IM)
          (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod IM) (incPi ∘ ι) x) :=
        hcomp_eq ▸ hamb_emb.isImmersion.mfderiv_injective smooth_ne_zero x
      rw [mfderiv_comp x (hincPi.mdifferentiableAt smooth_ne_zero)
        (hι_smooth.mdifferentiableAt smooth_ne_zero), ContinuousLinearMap.coe_comp] at hinj
      exact Injective.of_comp hinj
    have hι_pull : SmoothForm.mpullback ι hι_smooth (piSymplecticForm n σU) = 0 := by
      rw [piSymplecticForm_def, map_sum]
      have hpull_amb := congrArg (SmoothForm.mpullback (Subtype.val : V₀ → Fin n → M)
        contMDiff_subtype_val) (mpullback_pairCycleMap_piSymplecticForm n ω₀)
      rw [map_zero, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp, piSymplecticForm_def,
        map_sum] at hpull_amb
      rw [← hpull_amb]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [σU]
      simp only [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
      rfl
    have hι_iso : (isSymplectic_piSymplecticForm n hSymp).isNondegenerate.IsIsotropicMap
        (ModelWithCorners.pi fun _ : Fin n ↦ IM) ι :=
      (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero hι_smooth).2 hι_pull
    have hι_lag : (isSymplectic_piSymplecticForm n hSymp).isNondegenerate.IsLagrangianEmbedding
        (ModelWithCorners.pi fun _ : Fin n ↦ IM) ι := by
      refine hι_iso.isLagrangianEmbedding_of_finrank ⟨hι_imm, hι_top_emb⟩ ?_
      simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, finrank_prod]
      ring
    have hdim : Module.finrank ℝ (Fin n → EM) = n * Module.finrank ℝ EM := by
      simp [Module.finrank_pi_fintype]
    have hrange : range ι = G.nCycleSet n ∩ (openPairCycleAmbient U n : Set (Fin n → U)) := by
      ext α
      constructor
      · rintro ⟨x, rfl⟩
        have hmemA : ι x ∈ openPairCycleAmbient U n :=
          (mem_openPairCycleAmbient_iff (ι x)).2 fun j k ↦ x.2 j k
        refine ⟨?_, hmemA⟩
        rw [LocalGroupoid.mem_nCycleSet_iff,
          isNCycle_openPairLocalGroupoid_iff_of_mem_openPairCycleAmbient hdiag hmemA]
        intro k
        change x.1 (cyclicSucc (cyclicPred k)) = x.1 k
        rw [cyclicSucc_cyclicPred]
      · rintro ⟨hcyc, hmemA⟩
        rw [LocalGroupoid.mem_nCycleSet_iff,
          isNCycle_openPairLocalGroupoid_iff_of_mem_openPairCycleAmbient hdiag hmemA] at hcyc
        let x : V₀ := ⟨fun k ↦ (α k).1.1, fun j k ↦ (mem_openPairCycleAmbient_iff α).1 hmemA j k⟩
        refine ⟨x, funext fun k ↦ Subtype.ext (Prod.ext rfl ?_)⟩
        dsimp only [ι, openPairCycleMap, x]
        have hc := hcyc (cyclicSucc k)
        rw [cyclicPred_cyclicSucc] at hc
        exact hc.symm
    exact isEmbeddedLagrangianSubmanifold_of_range_eq hι_lag hdim hrange

/-- **Cotangent zero-section neighborhood transport.** Given an open neighborhood
$V \subseteq T^\ast M$ of the zero section, an open neighborhood $U \subseteq M \times M$ of the
diagonal, and a symplectomorphism $f : V \simeq_m U$ sending the zero section $0_x \mapsto (x, x)$
and pulling $\pi_2^\ast\omega_0 - \pi_1^\ast\omega_0|_U$ back to $\omega_{T^\ast M}|_V$, the induced
local groupoid on $V$ is a local symplectic groupoid with source $\pi_2 \circ f$, target
$\pi_1 \circ f$, and unit $x \mapsto 0_x$. -/
theorem isLocalSymplecticGroupoid_of_cotangentPairDiffeomorph
    {ω₀ : SmoothTwoForm IM M} (hω : ω₀.IsSymplectic)
    (V : Opens (CotangentBundle IM M))
    (hzero : ∀ x : M, zeroSection (EM →L[ℝ] ℝ) (fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ) x ∈ V)
    (U : Opens (M × M)) (hdiag : ∀ x : M, (x, x) ∈ U)
    (f : V ≃ₘ⟮IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ), IM.prod IM⟯ U)
    (hf_zero : ∀ x : M,
      (f ⟨zeroSection (EM →L[ℝ] ℝ) (fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ) x, hzero x⟩ : M × M) =
        (x, x))
    (hf_symp : SmoothForm.mpullback f f.contMDiff
        (SmoothForm.mpullback (Subtype.val : U → M × M) contMDiff_subtype_val
          (pairSymplecticForm ω₀)) =
      SmoothForm.mpullback (Subtype.val : V → CotangentBundle IM M) contMDiff_subtype_val
        (CotangentBundle.symplecticForm IM M)) :
    let G_V : LocalGroupoid M V :=
      (openPairLocalGroupoid (U : Set (M × M)) hdiag : LocalGroupoid M U).comapEquiv f.toEquiv
    (∀ v : V, G_V.src v = (f v).1.2) ∧
    (∀ v : V, G_V.tgt v = (f v).1.1) ∧
    (∀ x : M, G_V.unit x =
      ⟨zeroSection (EM →L[ℝ] ℝ) (fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ) x, hzero x⟩) ∧
    IsLocalSymplecticGroupoid (S := V) IM (IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) G_V
      (SmoothForm.mpullback (Subtype.val : V → CotangentBundle IM M) contMDiff_subtype_val
        (CotangentBundle.symplecticForm IM M)) := by
  refine ⟨fun v ↦ by simp, fun v ↦ by simp, fun x ↦ ?_, ?_⟩
  · apply f.toEquiv.injective
    apply Subtype.ext
    rw [LocalGroupoid.comapEquiv_unit, openPairLocalGroupoid_unit, Equiv.apply_symm_apply]
    exact (hf_zero x).symm
  · exact (isLocalSymplecticGroupoid_openPairLocalGroupoid hω U hdiag).comapSymplectomorph f hf_symp

end PairInstances

end SymplecticPairGroupoid

end SymplecticGroupoid
