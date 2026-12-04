module

public import PaperLib.Geometry.Symplectic.Groupoid.PairGroupoid
public import TauCeti.Geometry.Manifold.MFDeriv.Pi
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# Local Symplectic Groupoids, Product Symplectic Forms, and Embedded Lagrangian Submanifolds

Symplectic foundations for finite products of symplectic and cotangent manifolds, embedded
Lagrangian submanifolds, and local symplectic groupoids with symplectomorphic pullback:

1. **Finite-product symplectic and cotangent forms**: `SymplecticGroupoid.piSymplecticForm`,
   proving closedness (`isClosed_piSymplecticForm`), fiberwise nondegeneracy
   (`isNondegenerate_piSymplecticForm`), symplecticity (`isSymplectic_piSymplecticForm`), and
   pullback invariance under coordinatewise diffeomorphisms `SymplecticGroupoid.piDiffeomorph`;
   and `SymplecticGroupoid.Cotangent.piLiouvilleForm` and
   `SymplecticGroupoid.Cotangent.piSymplecticForm`, proving
   $\omega_{T^\ast M}^{\oplus n} = -d\lambda_{T^\ast M}^{\oplus n}$ and symplecticity.
2. **Embedded Lagrangian submanifolds and local symplectic groupoids**:
   `SymplecticGroupoid.IsEmbeddedLagrangianSubmanifold` and
   `SymplecticGroupoid.IsLocalSymplecticGroupoid`, requiring a local Lie groupoid with symplectic
   form $\sigma$, Lagrangian unit embedding, anti-symplectic inversion on `invDom`, and embedded
   Lagrangian $n$-cycle neighborhoods $\Sigma_n \cap \mathcal{U}$ in $(S^n, \sigma^{\oplus n})$ for
   all $n \ge 2$ (and consequently all $n \ge 1$), together with symplectomorphic pullback
   `SymplecticGroupoid.IsLocalSymplecticGroupoid.comapSymplectomorph`.

## Main declarations

* `SymplecticGroupoid.piSymplecticForm`, `SymplecticGroupoid.isClosed_piSymplecticForm`,
  `SymplecticGroupoid.isNondegenerate_piSymplecticForm`,
  `SymplecticGroupoid.isSymplectic_piSymplecticForm`,
  `SymplecticGroupoid.piDiffeomorph`.
* `SymplecticGroupoid.Cotangent.piLiouvilleForm`,
  `SymplecticGroupoid.Cotangent.piSymplecticForm`,
  `SymplecticGroupoid.Cotangent.piSymplecticForm_eq_neg_mextDerivₗ`,
  `SymplecticGroupoid.Cotangent.isSymplectic_piSymplecticForm`.
* `SymplecticGroupoid.IsEmbeddedLagrangianSubmanifold`,
  `SymplecticGroupoid.isEmbeddedLagrangianSubmanifold_of_range_eq`,
  `SymplecticGroupoid.IsEmbeddedLagrangianSubmanifold.preimage_diffeomorph`.
* `SymplecticGroupoid.IsLocalLieGroupoid.invOpens`,
  `SymplecticGroupoid.IsLocalLieGroupoid.invRestrict`,
  `SymplecticGroupoid.IsLocalSymplecticGroupoid`,
  `SymplecticGroupoid.IsLocalSymplecticGroupoid.exists_isLagrangianSubmanifold_nCycle_of_pos`,
  `SymplecticGroupoid.IsLocalSymplecticGroupoid.comapSymplectomorph`.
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

/-! ### 1. Finite-product symplectic and Liouville forms -/

section PiSymplectic

variable {ES HS S ES' HS' S' : Type*}
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup ES'] [NormedSpace ℝ ES'] [TopologicalSpace HS']
  {IS : ModelWithCorners ℝ ES HS} {IS' : ModelWithCorners ℝ ES' HS'}
  [TopologicalSpace S] [ChartedSpace HS S] [IsManifold IS ∞ S]
  [TopologicalSpace S'] [ChartedSpace HS' S'] [IsManifold IS' ∞ S']

/-- The finite-product two-form $\sum_{k=0}^{n-1} \mathrm{pr}_k^\ast \sigma$ on
$\mathrm{Fin}\,n \to S$ for a smooth two-form $\sigma$ on $S$. -/
def piSymplecticForm (n : ℕ) (σ : SmoothTwoForm IS S) :
    SmoothTwoForm (ModelWithCorners.pi fun _ : Fin n ↦ IS) (Fin n → S) :=
  ∑ k : Fin n, SmoothForm.mpullback (fun α : Fin n → S ↦ α k) contMDiff_apply σ

/-- Definitional unfolding of `SymplecticGroupoid.piSymplecticForm`. -/
theorem piSymplecticForm_def (n : ℕ) (σ : SmoothTwoForm IS S) :
    piSymplecticForm n σ =
      ∑ k : Fin n, SmoothForm.mpullback (fun α : Fin n → S ↦ α k) contMDiff_apply σ := by
  rfl

private lemma eval₂_sum {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    (s : Finset ι) (f : ι → SmoothTwoForm I X) (x : X) (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (∑ i ∈ s, f i) x v w =
      ∑ i ∈ s, SmoothBundleForm.eval₂ (f i) x v w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, SmoothBundleForm.eval₂_add, ih, Finset.sum_insert ha]

/-- Ordered-pair tangent evaluation of `piSymplecticForm n σ` sums the factor evaluations over
`k : Fin n`. -/
theorem eval₂_piSymplecticForm (n : ℕ) (σ : SmoothTwoForm IS S) (α : Fin n → S)
    (v w : TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ IS) α) :
    SmoothBundleForm.eval₂ (piSymplecticForm n σ) α v w =
      ∑ k : Fin n, SmoothBundleForm.eval₂ σ (α k)
        ((tangentSpaceCastModel IS (α k)).symm
          (tangentSpaceCastModel (ModelWithCorners.pi fun _ : Fin n ↦ IS) α v k))
        ((tangentSpaceCastModel IS (α k)).symm
          (tangentSpaceCastModel (ModelWithCorners.pi fun _ : Fin n ↦ IS) α w k)) := by
  rw [piSymplecticForm_def, eval₂_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [SmoothForm.eval₂_mpullback]
  have hproj := mfderiv_apply (I := fun _ : Fin n ↦ IS) k α
  have hv_k : mfderiv (ModelWithCorners.pi fun _ : Fin n ↦ IS) IS (fun β : Fin n → S ↦ β k) α v =
      (tangentSpaceCastModel IS (α k)).symm
        (tangentSpaceCastModel (ModelWithCorners.pi fun _ : Fin n ↦ IS) α v k) :=
    congrArg (fun L ↦ L v) hproj
  have hw_k : mfderiv (ModelWithCorners.pi fun _ : Fin n ↦ IS) IS (fun β : Fin n → S ↦ β k) α w =
      (tangentSpaceCastModel IS (α k)).symm
        (tangentSpaceCastModel (ModelWithCorners.pi fun _ : Fin n ↦ IS) α w k) :=
    congrArg (fun L ↦ L w) hproj
  rw [hv_k, hw_k]

/-- If $\sigma$ is closed on $S$, then `piSymplecticForm n σ` is closed on
$\mathrm{Fin}\,n \to S$. -/
theorem isClosed_piSymplecticForm (n : ℕ) {σ : SmoothTwoForm IS S} (hσ : σ.IsClosed) :
    (piSymplecticForm n σ).IsClosed := by
  rw [SmoothForm.isClosed_iff_mextDerivₗ_eq_zero] at hσ ⊢
  rw [piSymplecticForm_def, map_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [SmoothForm.mextDerivₗ_mpullback, hσ, map_zero]

/-- If $\sigma$ is fiberwise nondegenerate on $S$, then `piSymplecticForm n σ` is fiberwise
nondegenerate on $\mathrm{Fin}\,n \to S$. -/
theorem isNondegenerate_piSymplecticForm (n : ℕ) {σ : SmoothTwoForm IS S}
    (hσ : σ.IsNondegenerate) : (piSymplecticForm n σ).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_separatingLeft] at hσ ⊢
  intro α v hv
  let IS_pi := ModelWithCorners.pi fun _ : Fin n ↦ IS
  apply (tangentSpaceCastModel IS_pi α).injective
  rw [map_zero]
  funext k
  apply (tangentSpaceCastModel IS (α k)).symm.injective
  rw [Pi.zero_apply, map_zero]
  refine hσ (α k) _ fun u ↦ ?_
  let w_vec : Fin n → ES := Pi.single k (tangentSpaceCastModel IS (α k) u)
  let w_tan : TangentSpace IS_pi α := (tangentSpaceCastModel IS_pi α).symm w_vec
  have hw := hv w_tan
  rw [eval₂_piSymplecticForm] at hw
  have hw_cast : tangentSpaceCastModel IS_pi α w_tan = w_vec :=
    (tangentSpaceCastModel IS_pi α).apply_symm_apply w_vec
  rw [hw_cast] at hw
  rw [← hw, Finset.sum_eq_single k]
  · dsimp only [w_vec]
    rw [Pi.single_eq_same, ContinuousLinearEquiv.symm_apply_apply]
  · intro j _ hjk
    dsimp only [w_vec]
    rw [Pi.single_eq_of_ne hjk, map_zero, ← SmoothForm.bilinFormAt_apply, map_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- If $\sigma$ is a symplectic form on $S$, then `piSymplecticForm n σ` is a symplectic form on
$\mathrm{Fin}\,n \to S$. -/
theorem isSymplectic_piSymplecticForm (n : ℕ) {σ : SmoothTwoForm IS S}
    (hσ : σ.IsSymplectic) : (piSymplecticForm n σ).IsSymplectic :=
  ⟨isClosed_piSymplecticForm n hσ.isClosed, isNondegenerate_piSymplecticForm n hσ.isNondegenerate⟩

omit [IsManifold IS ∞ S] [IsManifold IS' ∞ S'] in
/-- Coordinatewise diffeomorphism $(\mathrm{Fin}\,n \to S) \simeq_m (\mathrm{Fin}\,n \to S')$
induced by a diffeomorphism $e : S \simeq_m S'$. -/
def piDiffeomorph (n : ℕ) (e : S ≃ₘ⟮IS, IS'⟯ S') :
    (Fin n → S) ≃ₘ⟮ModelWithCorners.pi fun _ : Fin n ↦ IS,
      ModelWithCorners.pi fun _ : Fin n ↦ IS'⟯ (Fin n → S') where
  toEquiv := Equiv.piCongrRight fun _ ↦ e.toEquiv
  contMDiff_toFun := ContMDiff.piMap fun _ ↦ e.contMDiff
  contMDiff_invFun := ContMDiff.piMap fun _ ↦ e.symm.contMDiff

omit [IsManifold IS ∞ S] [IsManifold IS' ∞ S'] in
@[simp]
theorem coe_piDiffeomorph (n : ℕ) (e : S ≃ₘ⟮IS, IS'⟯ S') :
    ⇑(piDiffeomorph n e) = Pi.map fun _ : Fin n ↦ (e : S → S') := by
  rfl

omit [IsManifold IS ∞ S] [IsManifold IS' ∞ S'] in
@[simp]
theorem piDiffeomorph_apply (n : ℕ) (e : S ≃ₘ⟮IS, IS'⟯ S') (α : Fin n → S) (k : Fin n) :
    piDiffeomorph n e α k = e (α k) := by
  rfl

omit [IsManifold IS ∞ S] [IsManifold IS' ∞ S'] in
@[simp]
theorem piDiffeomorph_symm (n : ℕ) (e : S ≃ₘ⟮IS, IS'⟯ S') :
    (piDiffeomorph n e).symm = piDiffeomorph n e.symm := by
  ext α k; rfl

/-- Coordinatewise pullback of `piSymplecticForm` along `Pi.map (fun _ ↦ e)` equals
`piSymplecticForm` of the factor pullback. -/
theorem mpullback_piMap_piSymplecticForm (n : ℕ) (e : S ≃ₘ⟮IS, IS'⟯ S')
    (σ' : SmoothTwoForm IS' S') :
    SmoothForm.mpullback (Pi.map fun _ : Fin n ↦ (e : S → S'))
        (ContMDiff.piMap fun _ ↦ e.contMDiff) (piSymplecticForm n σ') =
      piSymplecticForm n (SmoothForm.mpullback e e.contMDiff σ') := by
  simp only [piSymplecticForm_def, map_sum, ← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
  rfl

/-- Coordinatewise pullback of `piSymplecticForm` along `piDiffeomorph n e`. -/
theorem mpullback_piDiffeomorph_piSymplecticForm (n : ℕ) (e : S ≃ₘ⟮IS, IS'⟯ S')
    (σ' : SmoothTwoForm IS' S') :
    SmoothForm.mpullback (piDiffeomorph n e) (piDiffeomorph n e).contMDiff
        (piSymplecticForm n σ') =
      piSymplecticForm n (SmoothForm.mpullback e e.contMDiff σ') :=
  mpullback_piMap_piSymplecticForm n e σ'

end PiSymplectic

namespace Cotangent

section PiCotangentForms

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (I : ModelWithCorners ℝ EM HM) (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]

/-- The finite-product Liouville one-form $\sum_{k=0}^{n-1} \mathrm{pr}_k^\ast \lambda_{T^\ast M}$
on $\mathrm{Fin}\,n \to T^\ast M$. -/
def piLiouvilleForm [IsManifold I 2 M] (n : ℕ) :
    SmoothForm (ModelWithCorners.pi fun _ : Fin n ↦ I.prod 𝓘(ℝ, EM →L[ℝ] ℝ))
      (Fin n → CotangentBundle I M) ℝ 1 :=
  ∑ k : Fin n, SmoothForm.mpullback (fun α : Fin n → CotangentBundle I M ↦ α k) contMDiff_apply
    (CotangentBundle.liouvilleForm I M)

/-- Definitional unfolding of `SymplecticGroupoid.Cotangent.piLiouvilleForm`. -/
theorem piLiouvilleForm_def [IsManifold I 2 M] (n : ℕ) :
    piLiouvilleForm I M n =
      ∑ k : Fin n, SmoothForm.mpullback (fun α : Fin n → CotangentBundle I M ↦ α k)
        contMDiff_apply (CotangentBundle.liouvilleForm I M) := by
  rfl

/-- The finite-product canonical symplectic two-form on $\mathrm{Fin}\,n \to T^\ast M$. -/
def piSymplecticForm [IsManifold I ∞ M] (n : ℕ) :
    SmoothTwoForm (ModelWithCorners.pi fun _ : Fin n ↦ I.prod 𝓘(ℝ, EM →L[ℝ] ℝ))
      (Fin n → CotangentBundle I M) :=
  SymplecticGroupoid.piSymplecticForm n (CotangentBundle.symplecticForm I M)

/-- Definitional unfolding of `SymplecticGroupoid.Cotangent.piSymplecticForm`. -/
theorem piSymplecticForm_def [IsManifold I ∞ M] (n : ℕ) :
    piSymplecticForm I M n =
      SymplecticGroupoid.piSymplecticForm n (CotangentBundle.symplecticForm I M) := by
  rfl

/-- On $\mathrm{Fin}\,n \to T^\ast M$, the product canonical symplectic form is minus the exterior
derivative of `piLiouvilleForm`. -/
theorem piSymplecticForm_eq_neg_mextDerivₗ [IsManifold I ∞ M] (n : ℕ) :
    piSymplecticForm I M n =
      -mextDerivₗ (ModelWithCorners.pi fun _ : Fin n ↦ I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) 1
        (piLiouvilleForm I M n) := by
  rw [piSymplecticForm_def, SymplecticGroupoid.piSymplecticForm_def, piLiouvilleForm_def, map_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [CotangentBundle.symplecticForm_eq_neg_mextDerivₗ, map_neg, SmoothForm.mextDerivₗ_mpullback]

/-- The product canonical symplectic form on $\mathrm{Fin}\,n \to T^\ast M$ is symplectic. -/
theorem isSymplectic_piSymplecticForm [IsManifold I ∞ M] (n : ℕ) :
    (piSymplecticForm I M n).IsSymplectic :=
  SymplecticGroupoid.isSymplectic_piSymplecticForm n
    (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M))

end PiCotangentForms

end Cotangent

/-! ### 2. Embedded Lagrangian submanifolds and `IsLocalSymplecticGroupoid` -/

section EmbeddedLagrangianAndGroupoid

/-- A subset $Z \subseteq X$ of a symplectic/nondegenerate manifold $(X, \sigma)$ is a
$d$-dimensional **embedded Lagrangian submanifold** if $Z$ admits a $C^\infty$ atlas modeled on
$\mathbb{R}^d$ under its subspace topology making the inclusion $Z \hookrightarrow X$ a
$C^\infty$ Lagrangian embedding. -/
def IsEmbeddedLagrangianSubmanifold
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    {σ : SmoothTwoForm IX X} (hσ : σ.IsNondegenerate) (d : ℕ) (Z : Set X) : Prop :=
  ∃ cs : ChartedSpace (Fin d → ℝ) Z,
    @IsManifold ℝ _ (Fin d → ℝ) _ _ (Fin d → ℝ) _ 𝓘(ℝ, Fin d → ℝ) ∞ Z _ cs ∧
    @SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding EX HX X (Fin d → ℝ) (Fin d → ℝ) Z
      _ _ _ IX _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) _ cs σ hσ Subtype.val

/-- Definitional unfolding of `SymplecticGroupoid.IsEmbeddedLagrangianSubmanifold`. -/
theorem isEmbeddedLagrangianSubmanifold_def
    {EX HX X : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold IX ∞ X]
    {σ : SmoothTwoForm IX X} (hσ : σ.IsNondegenerate) (d : ℕ) (Z : Set X) :
    IsEmbeddedLagrangianSubmanifold hσ d Z ↔
      ∃ cs : ChartedSpace (Fin d → ℝ) Z,
        @IsManifold ℝ _ (Fin d → ℝ) _ _ (Fin d → ℝ) _ 𝓘(ℝ, Fin d → ℝ) ∞ Z _ cs ∧
        @SmoothTwoForm.IsNondegenerate.IsLagrangianEmbedding EX HX X (Fin d → ℝ) (Fin d → ℝ) Z
          _ _ _ IX _ _ _ _ _ _ 𝓘(ℝ, Fin d → ℝ) _ cs σ hσ Subtype.val := by
  rfl

/-- Any $C^\infty$ Lagrangian embedding $\iota : P \to X$ from a $d$-dimensional boundaryless
manifold $(P, JP)$ onto $Z = \mathrm{range}\,\iota$ endows $Z$ with the structure of an embedded
Lagrangian submanifold of $(X, \sigma)$. -/
theorem isEmbeddedLagrangianSubmanifold_of_range_eq
    {EX HX X EP HP P : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] [IX.Boundaryless] [FiniteDimensional ℝ EX]
    [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    {JP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
    [IsManifold JP ∞ P] [JP.Boundaryless] [FiniteDimensional ℝ EP]
    {σ : SmoothTwoForm IX X} {hσ : σ.IsNondegenerate} {ι : P → X}
    (hι : hσ.IsLagrangianEmbedding JP ι) {d : ℕ} (hd : Module.finrank ℝ EP = d)
    {Z : Set X} (hZ : range ι = Z) :
    IsEmbeddedLagrangianSubmanifold hσ d Z := by
  let L : EP ≃L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (hd.trans (Module.finrank_fin_fun ℝ).symm)
  let hhe : P ≃ₜ Z := hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hZ)
  let θ (p : P) := extChartPartialDiffeomorph JP ∞ p
  let W (p : P) : Opens (Fin d → ℝ) :=
    ⟨L.symm ⁻¹' (θ p).target, (θ p).open_target.preimage L.symm.continuous⟩
  let S_open (p : P) : Opens P := ⟨(θ p).source, (θ p).open_source⟩
  let T_open (p : P) : Opens EP := ⟨(θ p).target, (θ p).open_target⟩
  let L_diffeo (p : P) : W p ≃ₘ⟮𝓘(ℝ, Fin d → ℝ), 𝓘(ℝ, EP)⟯ T_open p :=
    { toEquiv :=
        { toFun := fun w ↦ ⟨L.symm w.1, w.2⟩
          invFun := fun u ↦ ⟨L u.1, by
            change L.symm (L u.1) ∈ (θ p).target
            rw [L.symm_apply_apply]
            exact u.2⟩
          left_inv := fun w ↦ Subtype.ext (L.apply_symm_apply w.1)
          right_inv := fun u ↦ Subtype.ext (L.symm_apply_apply u.1) }
      contMDiff_toFun :=
        (ContMDiff.subtypeVal_comp_iff (T_open p) _).1
          (L.symm.contDiff.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun :=
        (ContMDiff.subtypeVal_comp_iff (W p) _).1
          (L.contDiff.contMDiff.comp contMDiff_subtype_val) }
  let Ψ (p : P) : W p ≃ₘ⟮𝓘(ℝ, Fin d → ℝ), JP⟯ S_open p :=
    (L_diffeo p).trans (θ p).toDiffeomorphSourceTarget.symm
  let φ (p : P) : W p → Z := fun w ↦ hhe ((Ψ p w : S_open p) : P)
  have hopen (p : P) : IsOpenEmbedding (φ p) :=
    hhe.isOpenEmbedding.comp
      ((S_open p).isOpen.isOpenEmbedding_subtypeVal.comp (Ψ p).toHomeomorph.isOpenEmbedding)
  have hcover (z : Z) : ∃ p w, φ p w = z := by
    let p : P := hhe.symm z
    have hp : p ∈ (θ p).source :=
      (mem_extChartPartialDiffeomorph_source JP ∞ p).2 BoundarylessManifold.isInteriorPoint
    refine ⟨p, (Ψ p).symm ⟨p, hp⟩, ?_⟩
    simp [φ, p]
  have hg_comp (p : P) : (Subtype.val : Z → X) ∘ φ p = (ι ∘ Subtype.val) ∘ Ψ p := rfl
  have hg_imm (p : P) :
      Manifold.IsImmersion 𝓘(ℝ, Fin d → ℝ) IX ∞ ((Subtype.val : Z → X) ∘ φ p) := by
    rw [hg_comp p]
    have h1 : ContMDiff 𝓘(ℝ, Fin d → ℝ) IX ∞ ((ι ∘ Subtype.val) ∘ Ψ p) :=
      (hι.isImmersion.contMDiff.comp contMDiff_subtype_val).comp (Ψ p).contMDiff
    refine h1.isImmersion_of_injective_mfderiv one_le_smooth fun w ↦ ?_
    rw [(Ψ p).mfderiv_comp_diffeomorph smooth_ne_zero (ι ∘ Subtype.val) w,
      ContinuousLinearMap.coe_comp]
    have hinj_sub : Injective (mfderiv JP IX (ι ∘ (Subtype.val : S_open p → P)) (Ψ p w)) :=
      ((hι.isSmoothEmbedding.comp_subtypeVal (S_open p)).isImmersion.mfderiv_injective
        smooth_ne_zero (Ψ p w))
    exact hinj_sub.comp ((Ψ p).isInvertible_mfderiv smooth_ne_zero).injective
  have hdeck := exists_contMDiffAt_transition_of_isImmersion hopen
    (g := (Subtype.val : Z → X)) hg_imm
  let cs : ChartedSpace (Fin d → ℝ) Z :=
    chartedSpaceOfIsOpenEmbedding (H := Fin d → ℝ) hopen hcover
  let _ := cs
  have hman : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ Z :=
    isManifold_chartedSpaceOfIsOpenEmbedding hopen hcover hdeck
  have hlocal (p : P) : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ (φ p) :=
    isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding hopen hcover hdeck p
  have himm_Z : Manifold.IsImmersion 𝓘(ℝ, Fin d → ℝ) IX ∞ (Subtype.val : Z → X) := by
    refine isImmersion_iff_forall_isImmersionAt.2 fun z ↦ ?_
    obtain ⟨p, w, rfl⟩ := hcover z
    exact (isImmersionAt_comp_isLocalDiffeomorphAt_iff (hlocal p w)).1
      ((hg_imm p).isImmersionAt w)
  have hemb_Z : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) IX ∞ (Subtype.val : Z → X) :=
    ⟨himm_Z, IsEmbedding.subtypeVal⟩
  refine ⟨cs, hman, (hσ.isLagrangianEmbedding_iff_of_isSmoothEmbedding hemb_Z).2 ?_⟩
  rw [SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall]
  intro z
  obtain ⟨p, w, rfl⟩ := hcover z
  have hrange1 := (hlocal p w).range_mfderiv_comp (K := IX)
    (g := (Subtype.val : Z → X)) smooth_ne_zero
  rw [hg_comp p, (Ψ p).range_mfderiv_comp_diffeomorph smooth_ne_zero,
    Manifold.range_mfderiv_comp_subtype_val _] at hrange1
  rw [← hrange1]
  have hval : ((Subtype.val : Z → X) (φ p w)) = ι ((Ψ p w : S_open p) : P) := by
    simpa [Function.comp_apply] using congrFun (hg_comp p) w
  rw [hval]
  exact SmoothTwoForm.IsNondegenerate.isLagrangianMap_iff_forall.1 hι.isLagrangianMap _

/-- Preimage of an embedded Lagrangian submanifold along a symplectomorphism `e : X ≃ₘ⟮IX, IX'⟯ X'`
is an embedded Lagrangian submanifold of the same dimension. -/
theorem IsEmbeddedLagrangianSubmanifold.preimage_diffeomorph
    {EX HX X EX' HX' X' : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    [IsManifold IX ∞ X] [IX.Boundaryless] [FiniteDimensional ℝ EX]
    [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] [TopologicalSpace HX']
    {IX' : ModelWithCorners ℝ EX' HX'} [TopologicalSpace X'] [ChartedSpace HX' X']
    [IsManifold IX' ∞ X']
    {σ : SmoothTwoForm IX X} {hσ : σ.IsNondegenerate}
    {σ' : SmoothTwoForm IX' X'} {hσ' : σ'.IsNondegenerate}
    (e : X ≃ₘ⟮IX, IX'⟯ X') (he : SmoothForm.mpullback e e.contMDiff σ' = σ)
    {d : ℕ} {Z' : Set X'} (hZ' : IsEmbeddedLagrangianSubmanifold hσ' d Z') :
    IsEmbeddedLagrangianSubmanifold hσ d (e ⁻¹' Z') := by
  obtain ⟨cs', _, hL'⟩ := hZ'
  let _ := cs'
  let ι : Z' → X := e.symm ∘ (Subtype.val : Z' → X')
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin d → ℝ) IX ∞ ι :=
    e.symm.isSmoothEmbedding_comp one_le_smooth hL'.isSmoothEmbedding
  have hlag_map : hσ.IsLagrangianMap 𝓘(ℝ, Fin d → ℝ) ι := by
    refine (hσ.isLagrangianMap_diffeomorph_comp_iff (hσ₂ := hσ') e he).1 ?_
    have heq : (e : X → X') ∘ ι = Subtype.val := funext fun z ↦ e.apply_symm_apply z.1
    rw [heq]
    exact hL'.isLagrangianMap
  have hlag_emb : hσ.IsLagrangianEmbedding 𝓘(ℝ, Fin d → ℝ) ι :=
    (hσ.isLagrangianEmbedding_iff_of_isSmoothEmbedding hemb).2 hlag_map
  have hrange : range ι = e ⁻¹' Z' := by
    ext x
    simp only [ι, mem_range, Function.comp_apply, Subtype.exists, mem_preimage]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by rw [← hyx, e.apply_symm_apply]; exact hy,
      fun hx ↦ ⟨e x, hx, e.symm_apply_apply x⟩⟩
  exact isEmbeddedLagrangianSubmanifold_of_range_eq hlag_emb (Module.finrank_fin_fun ℝ) hrange

section InvRestrict

variable {EM HM M ES HS S : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
  [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IM.Boundaryless] [IS.Boundaryless]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES]
  {G : LocalGroupoid M S}

/-- The open submanifold `invDom` of a smooth local Lie groupoid. -/
def IsLocalLieGroupoid.invOpens (hG : IsLocalLieGroupoid IM IS G) : Opens S :=
  ⟨G.invDom, hG.isOpen_invDom⟩

@[simp]
theorem IsLocalLieGroupoid.coe_invOpens (hG : IsLocalLieGroupoid IM IS G) :
    (hG.invOpens : Set S) = G.invDom := by
  rfl

/-- The restricted inversion map `invOpens → invOpens` of a smooth local Lie groupoid. -/
def IsLocalLieGroupoid.invRestrict (hG : IsLocalLieGroupoid IM IS G)
    (z : hG.invOpens) : hG.invOpens :=
  ⟨G.inv z.1, G.inv_mem_invDom z.2⟩

@[simp]
theorem IsLocalLieGroupoid.coe_invRestrict (hG : IsLocalLieGroupoid IM IS G)
    (z : hG.invOpens) : (hG.invRestrict z : S) = G.inv z.1 := by
  rfl

/-- Restricted inversion on `invOpens` is smooth. -/
theorem IsLocalLieGroupoid.contMDiff_invRestrict (hG : IsLocalLieGroupoid IM IS G) :
    ContMDiff IS IS ∞ hG.invRestrict :=
  (ContMDiff.subtypeVal_comp_iff hG.invOpens hG.invRestrict).1
    (hG.contMDiffOn_inv.comp_contMDiff contMDiff_subtype_val fun z ↦ z.2)

end InvRestrict

section Def

variable {EM HM M ES HS S : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]

/-- A **local symplectic groupoid** $(G, \sigma)$ over $(M, IM)$ on $(S, IS)$ is a smooth local Lie
groupoid equipped with a symplectic form $\sigma$ such that the unit map $\epsilon : M \to S$ is a
Lagrangian embedding, inversion is anti-symplectic on its open domain `invDom`, and for every
$n \ge 2$ there exists an open neighborhood $\mathcal{U} \subseteq S^n$ of the unit diagonal such
that $\Sigma_n \cap \mathcal{U}$ is an $(n \cdot \dim M)$-dimensional embedded Lagrangian
submanifold of $(S^n, \sigma^{\oplus n})$. -/
structure IsLocalSymplecticGroupoid (IM : ModelWithCorners ℝ EM HM) (IS : ModelWithCorners ℝ ES HS)
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
    [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IM.Boundaryless] [IS.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES]
    (G : LocalGroupoid M S) (σ : SmoothTwoForm IS S) : Prop where
  /-- Underlying smooth local Lie groupoid structure. -/
  isLocalLieGroupoid : IsLocalLieGroupoid IM IS G
  /-- The two-form $\sigma$ on $S$ is symplectic. -/
  isSymplectic : σ.IsSymplectic
  /-- The unit map $\epsilon : M \to S$ is a smooth Lagrangian embedding. -/
  isLagrangianEmbedding_unit : isSymplectic.isNondegenerate.IsLagrangianEmbedding IM G.unit
  /-- Inversion $i : \mathrm{invOpens} \to \mathrm{invOpens}$ pulls the restricted symplectic form
  back to its negative. -/
  mpullback_inv_eq_neg :
    SmoothForm.mpullback isLocalLieGroupoid.invRestrict
        isLocalLieGroupoid.contMDiff_invRestrict
        (SmoothForm.mpullback (Subtype.val : isLocalLieGroupoid.invOpens → S)
          contMDiff_subtype_val σ) =
      -SmoothForm.mpullback (Subtype.val : isLocalLieGroupoid.invOpens → S)
        contMDiff_subtype_val σ
  /-- For every $n \ge 2$, the $n$-cycle locus $\Sigma_n$ intersected with some open neighborhood
  $\mathcal{U}$ of the unit diagonal in $S^n$ is an $(n \cdot \dim M)$-dimensional embedded
  Lagrangian submanifold for `piSymplecticForm n σ`. -/
  exists_isLagrangianSubmanifold_nCycle :
    ∀ {n : ℕ}, 2 ≤ n →
      ∃ 𝒰 : Opens (Fin n → S),
        range (fun x : M ↦ fun _ : Fin n ↦ G.unit x) ⊆ (𝒰 : Set (Fin n → S)) ∧
        IsEmbeddedLagrangianSubmanifold
          (isSymplectic_piSymplecticForm n isSymplectic).isNondegenerate
          (n * Module.finrank ℝ EM) (G.nCycleSet n ∩ (𝒰 : Set (Fin n → S)))

/-- Extending `exists_isLagrangianSubmanifold_nCycle` to all $1 \le n$ (for $n = 1$, $\Sigma_1$ is
the embedded Lagrangian unit image $\epsilon(M)$). -/
theorem IsLocalSymplecticGroupoid.exists_isLagrangianSubmanifold_nCycle_of_pos
    {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
    [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
    [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IM.Boundaryless] [IS.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES]
    {G : LocalGroupoid M S} {σ : SmoothTwoForm IS S}
    (hG : IsLocalSymplecticGroupoid IM IS G σ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ 𝒰 : Opens (Fin n → S),
      range (fun x : M ↦ fun _ : Fin n ↦ G.unit x) ⊆ (𝒰 : Set (Fin n → S)) ∧
      IsEmbeddedLagrangianSubmanifold
        (isSymplectic_piSymplecticForm n hG.isSymplectic).isNondegenerate
        (n * Module.finrank ℝ EM) (G.nCycleSet n ∩ (𝒰 : Set (Fin n → S))) := by
  by_cases hn2 : 2 ≤ n
  · exact hG.exists_isLagrangianSubmanifold_nCycle hn2
  · obtain rfl : n = 1 := by omega
    refine ⟨⊤, subset_univ _, ?_⟩
    let e₁ : S ≃ₘ⟮IS, ModelWithCorners.pi fun _ : Fin 1 ↦ IS⟯ (Fin 1 → S) :=
      { toEquiv := (Equiv.funUnique (Fin 1) S).symm
        contMDiff_toFun := contMDiff_pi_iff.2 fun _ ↦ contMDiff_id
        contMDiff_invFun := contMDiff_apply }
    have hp1 : SmoothForm.mpullback e₁ e₁.contMDiff (piSymplecticForm 1 σ) = σ := by
      rw [piSymplecticForm_def, Fintype.sum_unique, ← LinearMap.comp_apply,
        ← SmoothForm.mpullback_comp]
      have hid : (fun α : Fin 1 → S ↦ α default) ∘ ⇑e₁ = id := rfl
      simp only [hid, SmoothForm.mpullback_id, LinearMap.id_apply]
    let hnd1 := (isSymplectic_piSymplecticForm 1 hG.isSymplectic).isNondegenerate
    have hunit1 : hnd1.IsLagrangianEmbedding IM (e₁ ∘ G.unit) := by
      have hemb : Manifold.IsSmoothEmbedding IM (ModelWithCorners.pi fun _ : Fin 1 ↦ IS) ∞
          (e₁ ∘ G.unit) :=
        e₁.isSmoothEmbedding_comp one_le_smooth hG.isLagrangianEmbedding_unit.isSmoothEmbedding
      refine (hnd1.isLagrangianEmbedding_iff_of_isSmoothEmbedding hemb).2 ?_
      exact (hG.isSymplectic.isNondegenerate.isLagrangianMap_diffeomorph_comp_iff e₁ hp1).2
        hG.isLagrangianEmbedding_unit.isLagrangianMap
    have hrange1 : range (e₁ ∘ G.unit) = G.nCycleSet 1 ∩ (⊤ : Opens (Fin 1 → S)) := by
      ext α
      simp only [Opens.coe_top, inter_univ, G.mem_nCycleSet_one_iff, mem_range, Function.comp_apply]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, congrFun hx 0⟩, fun ⟨x, hx⟩ ↦ ⟨x, ?_⟩⟩
      ext i
      rw [Subsingleton.elim i 0]
      exact hx
    exact isEmbeddedLagrangianSubmanifold_of_range_eq hunit1 (one_mul _).symm hrange1

/-- Transport an `IsLocalSymplecticGroupoid` structure along any symplectomorphism
`f : S ≃ₘ⟮IS, IS'⟯ S'` satisfying `f^* σ' = σ`. -/
theorem IsLocalSymplecticGroupoid.comapSymplectomorph
    {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
    {ES' HS' S' : Type*} [NormedAddCommGroup ES'] [NormedSpace ℝ ES'] [TopologicalSpace HS']
    {IS' : ModelWithCorners ℝ ES' HS'}
    [TopologicalSpace M] [ChartedSpace HM M]
    [TopologicalSpace S] [ChartedSpace HS S]
    [TopologicalSpace S'] [ChartedSpace HS' S']
    [IsManifold IM ∞ M] [IsManifold IS ∞ S] [IsManifold IS' ∞ S']
    [IM.Boundaryless] [IS.Boundaryless] [IS'.Boundaryless]
    [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ ES']
    {G : LocalGroupoid M S'} {σ' : SmoothTwoForm IS' S'}
    (hG : IsLocalSymplecticGroupoid IM IS' G σ')
    (f : S ≃ₘ⟮IS, IS'⟯ S') {σ : SmoothTwoForm IS S}
    (hfσ : SmoothForm.mpullback f f.contMDiff σ' = σ) :
    IsLocalSymplecticGroupoid IM IS (G.comapEquiv f.toEquiv) σ := by
  have hLie : IsLocalLieGroupoid IM IS (G.comapEquiv f.toEquiv) :=
    hG.isLocalLieGroupoid.comapDiffeomorph f
  have hSymp : σ.IsSymplectic := by
    rw [← hfσ]
    exact (f.isLocalDiffeomorph.isSymplectic_mpullback_iff f.surjective).2 hG.isSymplectic
  have hUnit : hSymp.isNondegenerate.IsLagrangianEmbedding IM (G.comapEquiv f.toEquiv).unit := by
    have hunit_eq : (G.comapEquiv f.toEquiv).unit = ⇑f.symm ∘ G.unit :=
      funext (G.comapEquiv_unit f.toEquiv)
    rw [hunit_eq]
    have hemb : Manifold.IsSmoothEmbedding IM IS ∞ (f.symm ∘ G.unit) :=
      f.symm.isSmoothEmbedding_comp one_le_smooth hG.isLagrangianEmbedding_unit.isSmoothEmbedding
    refine (hSymp.isNondegenerate.isLagrangianEmbedding_iff_of_isSmoothEmbedding hemb).2 ?_
    refine (hSymp.isNondegenerate.isLagrangianMap_diffeomorph_comp_iff
      (hσ₂ := hG.isSymplectic.isNondegenerate) f hfσ).1 ?_
    have hcomp : (f : S → S') ∘ (⇑f.symm ∘ G.unit) = G.unit :=
      funext fun x ↦ f.apply_symm_apply (G.unit x)
    rw [hcomp]
    exact hG.isLagrangianEmbedding_unit.isLagrangianMap
  have hInv :
      SmoothForm.mpullback hLie.invRestrict hLie.contMDiff_invRestrict
        (SmoothForm.mpullback (Subtype.val : hLie.invOpens → S) contMDiff_subtype_val σ) =
      -SmoothForm.mpullback (Subtype.val : hLie.invOpens → S) contMDiff_subtype_val σ := by
    let φ_inv : hLie.invOpens → hG.isLocalLieGroupoid.invOpens :=
      fun z ↦ ⟨f z.1, (G.mem_comapEquiv_invDom_iff f.toEquiv z.1).1 z.2⟩
    have hφ_inv : ContMDiff IS IS' ∞ φ_inv :=
      (ContMDiff.subtypeVal_comp_iff hG.isLocalLieGroupoid.invOpens φ_inv).1
        (f.contMDiff.comp contMDiff_subtype_val)
    have hpull := congrArg (SmoothForm.mpullback φ_inv hφ_inv) hG.mpullback_inv_eq_neg
    rw [map_neg] at hpull
    simp only [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp] at hpull
    have h1 : ((Subtype.val : hG.isLocalLieGroupoid.invOpens → S') ∘
        hG.isLocalLieGroupoid.invRestrict) ∘ φ_inv =
        (f : S → S') ∘ (Subtype.val : hLie.invOpens → S) ∘ hLie.invRestrict := by
      funext z
      simp [φ_inv, LocalGroupoid.comapEquiv_inv]
    have h2 : (Subtype.val : hG.isLocalLieGroupoid.invOpens → S') ∘ φ_inv =
        (f : S → S') ∘ (Subtype.val : hLie.invOpens → S) := rfl
    have hpull_coe := congrArg Subtype.val hpull
    rw [NegMemClass.coe_neg, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback,
      h1, h2] at hpull_coe
    rw [← hfσ]
    simp only [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    apply Subtype.ext
    rwa [NegMemClass.coe_neg, SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  refine ⟨hLie, hSymp, hUnit, hInv, fun {n} hn ↦ ?_⟩
  obtain ⟨𝒰', hdiag', hZ'⟩ := hG.exists_isLagrangianSubmanifold_nCycle hn
  let F_pi := piDiffeomorph n f
  let 𝒰 : Opens (Fin n → S) := 𝒰'.comap ⟨F_pi, F_pi.continuous⟩
  refine ⟨𝒰, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only [𝒰]
    rw [SetLike.mem_coe, Opens.mem_comap]
    simp only [ContinuousMap.coe_mk, LocalGroupoid.comapEquiv_unit]
    have hfx : F_pi (fun _ : Fin n ↦ f.toEquiv.symm (G.unit x)) = fun _ : Fin n ↦ G.unit x := by
      ext k
      exact f.apply_symm_apply (G.unit x)
    rw [hfx]
    exact hdiag' ⟨x, rfl⟩
  · have hpi_pull : SmoothForm.mpullback F_pi F_pi.contMDiff (piSymplecticForm n σ') =
        piSymplecticForm n σ := by
      rw [mpullback_piDiffeomorph_piSymplecticForm, hfσ]
    have hpre := hZ'.preimage_diffeomorph
      (hσ := (isSymplectic_piSymplecticForm n hSymp).isNondegenerate) F_pi hpi_pull
    have hset : F_pi ⁻¹' (G.nCycleSet n ∩ (𝒰' : Set (Fin n → S'))) =
        (G.comapEquiv f.toEquiv).nCycleSet n ∩ (𝒰 : Set (Fin n → S)) := by
      ext α
      dsimp only [𝒰, F_pi]
      simp only [mem_preimage, mem_inter_iff, LocalGroupoid.mem_nCycleSet_iff,
        LocalGroupoid.isNCycle_comapEquiv_iff, SetLike.mem_coe, Opens.mem_comap,
        ContinuousMap.coe_mk]
      have hα : piDiffeomorph n f α = fun k ↦ f.toEquiv (α k) :=
        funext fun k ↦ piDiffeomorph_apply n f α k
      rw [hα]
    rwa [hset] at hpre

end Def

end EmbeddedLagrangianAndGroupoid

end SymplecticGroupoid
