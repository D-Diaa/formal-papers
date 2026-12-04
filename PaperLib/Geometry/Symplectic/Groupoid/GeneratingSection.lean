module

public import PaperLib.Geometry.Symplectic.Groupoid.SymplecticGroupoid

/-!
# Product Cotangent Generating Sections and Diagonal Germ Uniqueness

Coordinatewise differential generating sections $s_F : V_0 \to (T^\ast M)^n$ on open subsets
$V_0 \subseteq M^n$, their tautological Liouville pullback and exact Lagrangian embedding
properties, and germ uniqueness of generating functions around the diagonal $M_n \subseteq M^n$:

1. **Product cotangent generating sections**: `SymplecticGroupoid.piGeneratingSection` on open
   subsets $V_0 \subseteq M^n$, proving smoothness (`contMDiff_piGeneratingSection`), the
   tautological pullback identity $s_F^\ast \lambda^{\oplus n} = dF$
   (`mpullback_piGeneratingSection_piLiouvilleForm`), smooth embedding
   (`isSmoothEmbedding_piGeneratingSection`), exact Lagrangian map
   (`isExactLagrangianMap_piGeneratingSection`), and smooth Lagrangian embedding
   (`isLagrangianEmbedding_piGeneratingSection`) into $(T^\ast M)^n$.
2. **Germ uniqueness around the diagonal**:
   `SymplecticGroupoid.exists_opens_eq_of_piGeneratingSection_eq`, showing that two smooth
   functions $F_1, F_2$ vanishing along $M_n \subseteq M^n$ whose generating sections share the
   same image near the zero-section diagonal coincide on an open neighborhood of $M_n$.

## Main declarations

* `SymplecticGroupoid.piGeneratingSection`, `SymplecticGroupoid.piGeneratingSection_proj`,
  `SymplecticGroupoid.piGeneratingSection_snd_apply`,
  `SymplecticGroupoid.piGeneratingSection_snd_eq_mfderiv_update`,
  `SymplecticGroupoid.contMDiff_piGeneratingSection`.
* `SymplecticGroupoid.mpullback_piGeneratingSection_piLiouvilleForm`,
  `SymplecticGroupoid.isSmoothEmbedding_piGeneratingSection`,
  `SymplecticGroupoid.isExactLagrangianMap_piGeneratingSection`,
  `SymplecticGroupoid.isLagrangianEmbedding_piGeneratingSection`.
* `SymplecticGroupoid.exists_opens_eq_of_piGeneratingSection_eq`.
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

/-! ### 1. Product cotangent generating sections -/

section GeneratingSection

variable {EM HM M : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [TopologicalSpace M] [ChartedSpace HM M]

/-- The product cotangent generating section $s_F : V_0 \to \mathrm{Fin}\,n \to T^\ast M$ of a
smooth scalar function $F$ on an open subset $V_0 \subseteq \mathrm{Fin}\,n \to M$, sending $x$ and
$k$ to the partial differential of $F$ along the $k$-th factor over $x_k \in M$. -/
def piGeneratingSection (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯)
    (x : V₀) (k : Fin n) : CotangentBundle IM M :=
  let IM_pi := ModelWithCorners.pi fun _ : Fin n ↦ IM
  TotalSpace.mk' (EM →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ) (x.1 k)
    ((mvfderiv IM_pi F x).comp
      (((Manifold.tangentSpaceOpenEquiv (I := IM_pi) x).symm.toContinuousLinearMap).comp
        (((tangentSpaceCast IM_pi (update x.1 k (x.1 k)) x.1).toContinuousLinearMap).comp
          (mfderiv IM IM_pi (update x.1 k) (x.1 k)))))

variable {IM}

@[simp]
theorem piGeneratingSection_proj (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯) (x : V₀) (k : Fin n) :
    (piGeneratingSection IM n V₀ F x k).proj = x.1 k := by
  rfl

@[simp]
theorem piGeneratingSection_snd_apply (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯) (x : V₀) (k : Fin n)
    (v : TangentSpace IM (x.1 k)) :
    (piGeneratingSection IM n V₀ F x k).2 v =
      mvfderiv (ModelWithCorners.pi fun _ : Fin n ↦ IM) F x
        ((Manifold.tangentSpaceOpenEquiv
          (I := ModelWithCorners.pi fun _ : Fin n ↦ IM) x).symm
          (tangentSpaceCast (ModelWithCorners.pi fun _ : Fin n ↦ IM)
            (update x.1 k (x.1 k)) x.1
            (mfderiv IM (ModelWithCorners.pi fun _ : Fin n ↦ IM) (update x.1 k) (x.1 k) v))) := by
  rfl

private lemma mvfderiv_comp_update_apply (n : ℕ) {G_amb : (Fin n → M) → ℝ}
    {z w : Fin n → M} {k : Fin n} {y : M} (hy : update z k y = w)
    (hG_diff : MDifferentiableAt (ModelWithCorners.pi fun _ : Fin n ↦ IM) 𝓘(ℝ, ℝ) G_amb w)
    (v : TangentSpace IM y) :
    mvfderiv (ModelWithCorners.pi fun _ : Fin n ↦ IM) G_amb w
        (tangentSpaceCast (ModelWithCorners.pi fun _ : Fin n ↦ IM) (update z k y) w
          (mfderiv IM (ModelWithCorners.pi fun _ : Fin n ↦ IM) (update z k) y v)) =
      mfderiv IM 𝓘(ℝ, ℝ) (fun t : M ↦ G_amb (update z k t)) y v := by
  subst hy
  have hcast : ∀ u, tangentSpaceCast (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (update z k y) (update z k y) u = u := fun _ ↦ rfl
  rw [hcast, mvfderiv_apply_eq_mfderiv_apply]
  exact (mfderiv_comp_apply y hG_diff
    ((contMDiff_update (I := fun _ : Fin n ↦ IM) (n := ∞) z k).mdifferentiableAt
      smooth_ne_zero) v).symm

/-- Partial-derivative formula along `Function.update x.1 k` for any ambient extension `G_amb`
agreeing with `F` on `V₀`. -/
theorem piGeneratingSection_snd_eq_mfderiv_update (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯)
    {G_amb : (Fin n → M) → ℝ} (hG : ∀ z : V₀, G_amb z.1 = F z)
    (x : V₀) (k : Fin n) (v : TangentSpace IM (x.1 k)) :
    (piGeneratingSection IM n V₀ F x k).2 v =
      mfderiv IM 𝓘(ℝ, ℝ) (fun y : M ↦ G_amb (update x.1 k y)) (x.1 k) v := by
  let IM_pi := ModelWithCorners.pi fun _ : Fin n ↦ IM
  have hext : ContMDiffAt IM_pi 𝓘(ℝ, ℝ) ∞ G_amb x.1 := by
    have heq : G_amb =ᶠ[𝓝 x.1] Subtype.val.extend F 0 := by
      filter_upwards [V₀.isOpen.mem_nhds x.2] with z hz
      rw [hG ⟨z, hz⟩, Subtype.val_injective.extend_apply F 0 ⟨z, hz⟩]
    exact ((F.contMDiff x).extend_subtypeVal 0).congr_of_eventuallyEq heq
  have hcomp_F : (F : V₀ → ℝ) = G_amb ∘ (Subtype.val : V₀ → Fin n → M) :=
    funext fun z ↦ (hG z).symm
  have hmF : mvfderiv IM_pi F x =
      (mvfderiv IM_pi G_amb x.1).comp
        (Manifold.tangentSpaceOpenEquiv (I := IM_pi) x).toContinuousLinearMap := by
    ext u
    have hc := mfderiv_comp_apply x (hext.mdifferentiableAt smooth_ne_zero)
      (contMDiff_subtype_val.mdifferentiableAt smooth_ne_zero) u
    rw [← hcomp_F, Manifold.mfderiv_subtype_val] at hc
    rw [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply,
      mvfderiv_apply_eq_mfderiv_apply, hc]
  rw [piGeneratingSection_snd_apply, hmF, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  exact mvfderiv_comp_update_apply n (update_eq_self k x.1)
    (hext.mdifferentiableAt smooth_ne_zero) v

variable [IsManifold IM ∞ M]

/-- The product cotangent generating section `piGeneratingSection IM n V₀ F` is smooth. -/
theorem contMDiff_piGeneratingSection (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (piGeneratingSection IM n V₀ F) := by
  let IM_pi := ModelWithCorners.pi fun _ : Fin n ↦ IM
  refine contMDiff_pi_iff.2 fun k x₀ ↦ ?_
  let G_ext : (Fin n → M) → ℝ := Subtype.val.extend F 0
  have hG_eq : ∀ z : V₀, G_ext z.1 = F z := fun z ↦ Subtype.val_injective.extend_apply F 0 z
  have hG_at : ∀ z : V₀, ContMDiffAt IM_pi 𝓘(ℝ, ℝ) ∞ G_ext z.1 :=
    fun z ↦ (F.contMDiff z).extend_subtypeVal 0
  let updPair : V₀ × M → Fin n → M := fun q ↦ update q.1.1 k q.2
  have hupd_smooth : ContMDiff (IM_pi.prod IM) IM_pi ∞ updPair := by
    refine contMDiff_pi_iff.2 fun j ↦ ?_
    rcases eq_or_ne j k with rfl | hjk
    · simpa [updPair] using contMDiff_snd
    · have heq : (fun q : V₀ × M ↦ updPair q j) = fun q ↦ q.1.1 j :=
        funext fun q ↦ update_of_ne hjk q.2 q.1.1
      rw [heq]
      exact (contMDiff_apply (i := j)).comp (contMDiff_subtype_val.comp contMDiff_fst)
  have hupd_base : updPair (x₀, x₀.1 k) = x₀.1 := update_eq_self k x₀.1
  have hg_at : ContMDiffAt (IM_pi.prod IM) 𝓘(ℝ, ℝ) (∞ + 1) (G_ext ∘ updPair) (x₀, x₀.1 k) := by
    have htop : (∞ : ℕ∞ω) + 1 = ∞ := rfl
    rw [htop]
    exact (hupd_base ▸ hG_at x₀).comp (x₀, x₀.1 k) (hupd_smooth (x₀, x₀.1 k))
  have hb_at : ContMDiffAt IM_pi IM ∞ (fun x : V₀ ↦ x.1 k) x₀ :=
    ((contMDiff_apply (i := k)).comp contMDiff_subtype_val) x₀
  have hd := ContMDiffAt.mfderiv (fun x : V₀ ↦ fun y : M ↦ G_ext (update x.1 k y))
    (fun x : V₀ ↦ x.1 k) hg_at hb_at le_rfl
  rw [contMDiffAt_hom_bundle]
  refine ⟨hb_at, hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  ext v
  simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp,
    inTangentCoordinates, TangentBundle.continuousLinearMapAt_model_space,
    ContinuousLinearMap.comp_apply]
  exact piGeneratingSection_snd_eq_mfderiv_update n V₀ F hG_eq x k _

omit [IsManifold IM ∞ M] in
private lemma sum_tangentSpaceCast_mfderiv_update (n : ℕ) (V₀ : Opens (Fin n → M))
    (x : V₀) (w : TangentSpace (ModelWithCorners.pi fun _ : Fin n ↦ IM) x) :
    (∑ k : Fin n, tangentSpaceCast (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (update x.1 k (x.1 k)) x.1
      (mfderiv IM (ModelWithCorners.pi fun _ : Fin n ↦ IM) (update x.1 k) (x.1 k)
        (mfderiv (ModelWithCorners.pi fun _ : Fin n ↦ IM) IM (fun z : V₀ ↦ z.1 k) x w))) =
      Manifold.tangentSpaceOpenEquiv (I := ModelWithCorners.pi fun _ : Fin n ↦ IM) x w := by
  let IM_pi := ModelWithCorners.pi fun _ : Fin n ↦ IM
  apply (tangentSpaceCastModel IM_pi x.1).injective
  rw [map_sum]
  funext j
  let w_mod : Fin n → EM :=
    tangentSpaceCastModel IM_pi x.1 (Manifold.tangentSpaceOpenEquiv (I := IM_pi) x w)
  have hproj (k : Fin n) :
      mfderiv IM_pi IM (fun z : V₀ ↦ z.1 k) x w =
        (tangentSpaceCastModel IM (x.1 k)).symm (w_mod k) := by
    have hc := mfderiv_comp_apply x
      ((contMDiff_apply (Ii := fun _ : Fin n ↦ IM) (n := ∞) (i := k)).mdifferentiableAt
        smooth_ne_zero)
      (contMDiff_subtype_val.mdifferentiableAt smooth_ne_zero) w
    rw [Manifold.mfderiv_subtype_val, mfderiv_apply] at hc
    exact hc
  have hterm (k : Fin n) :
      tangentSpaceCastModel IM_pi x.1
        (tangentSpaceCast IM_pi (update x.1 k (x.1 k)) x.1
          (mfderiv IM IM_pi (update x.1 k) (x.1 k)
            (mfderiv IM_pi IM (fun z : V₀ ↦ z.1 k) x w))) j =
      Pi.single (M := fun _ : Fin n ↦ EM) k (w_mod k) j := by
    rw [hproj k]
    have hupd := mfderiv_update (I := fun _ : Fin n ↦ IM) x.1 k (x.1 k)
    have hval : tangentSpaceCastModel IM_pi x.1
        (tangentSpaceCast IM_pi (update x.1 k (x.1 k)) x.1
          (mfderiv IM IM_pi (update x.1 k) (x.1 k)
            ((tangentSpaceCastModel IM (x.1 k)).symm (w_mod k)))) =
        ContinuousLinearMap.pi (Pi.single k (ContinuousLinearMap.id ℝ EM)) (w_mod k) :=
      congrArg (fun L ↦ L (w_mod k)) hupd
    rw [hval, ContinuousLinearMap.pi_apply]
    rcases eq_or_ne j k with rfl | hjk
    · rw [Pi.single_eq_same, Pi.single_eq_same, ContinuousLinearMap.id_apply]
    · rw [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hjk, zero_apply]
  rw [Finset.sum_apply, Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_apply,
    Finset.univ_sum_single]

/-! ### 2. Liouville pullback, exact Lagrangian embedding, and diagonal germ uniqueness -/

/-- Tautological pullback identity: `piGeneratingSection IM n V₀ F` pulls
`Cotangent.piLiouvilleForm IM M n` back to `dF`. -/
theorem mpullback_piGeneratingSection_piLiouvilleForm (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯) :
    SmoothForm.mpullback (piGeneratingSection IM n V₀ F)
        (contMDiff_piGeneratingSection n V₀ F) (Cotangent.piLiouvilleForm IM M n) =
      mextDerivₗ (ModelWithCorners.pi fun _ : Fin n ↦ IM) 0
        ⟨RoughForm.ofFunction _ F,
          (isSmoothForm_ofFunction_iff.mpr F.contMDiff).mem_smoothBundleForms⟩ := by
  let IM_pi := ModelWithCorners.pi fun _ : Fin n ↦ IM
  apply Subtype.ext
  funext x
  ext v
  rw [Cotangent.piLiouvilleForm_def, map_sum, mextDerivₗ_apply, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  have hsum_eval : (∑ k : Fin n, SmoothForm.mpullback (piGeneratingSection IM n V₀ F)
      (contMDiff_piGeneratingSection n V₀ F)
      (SmoothForm.mpullback (fun α : Fin n → CotangentBundle IM M ↦ α k) contMDiff_apply
        (CotangentBundle.liouvilleForm IM M))).1 x v =
      ∑ k : Fin n, (SmoothForm.mpullback
        ((fun α : Fin n → CotangentBundle IM M ↦ α k) ∘ piGeneratingSection IM n V₀ F)
        (contMDiff_apply.comp (contMDiff_piGeneratingSection n V₀ F))
        (CotangentBundle.liouvilleForm IM M)).1 x v := by
    simp only [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp]
    have hcoe : ∀ (s : Finset (Fin n))
        (g : Fin n → SmoothForm IM_pi V₀ ℝ 1),
        (∑ k ∈ s, g k).1 x v = ∑ k ∈ s, (g k).1 x v := by
      intro s g
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, SmoothForm.add_toRoughForm, Pi.add_apply,
          ContinuousAlternatingMap.add_apply, ih, Finset.sum_insert ha]
    exact hcoe Finset.univ _
  rw [hsum_eval]
  have hterm (k : Fin n) :
      (SmoothForm.mpullback
        ((fun α : Fin n → CotangentBundle IM M ↦ α k) ∘ piGeneratingSection IM n V₀ F)
        (contMDiff_apply.comp (contMDiff_piGeneratingSection n V₀ F))
        (CotangentBundle.liouvilleForm IM M)).1 x v =
      mvfderiv IM_pi F x
        ((Manifold.tangentSpaceOpenEquiv (I := IM_pi) x).symm
          (tangentSpaceCast IM_pi (update x.1 k (x.1 k)) x.1
            (mfderiv IM IM_pi (update x.1 k) (x.1 k)
              (mfderiv IM_pi IM (fun z : V₀ ↦ z.1 k) x (v 0))))) := by
    rw [SmoothForm.coe_mpullback,
      CotangentBundle.mpullback_liouvilleForm_apply_of_proj_comp_eq (g := fun z : V₀ ↦ z.1 k)
        (fun _ ↦ rfl)
        ((contMDiff_apply.comp (contMDiff_piGeneratingSection n V₀ F) x).mdifferentiableAt
          smooth_ne_zero),
      Function.comp_apply, piGeneratingSection_snd_apply]
  simp only [hterm, ← map_sum]
  rw [sum_tangentSpaceCast_mfderiv_update, ContinuousLinearEquiv.symm_apply_apply]

/-- `piGeneratingSection IM n V₀ F` is a smooth embedding whenever `(M, IM)` is boundaryless and
finite-dimensional. -/
theorem isSmoothEmbedding_piGeneratingSection [IM.Boundaryless] [FiniteDimensional ℝ EM]
    (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯) :
    Manifold.IsSmoothEmbedding (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (piGeneratingSection IM n V₀ F) := by
  let projPi : (Fin n → CotangentBundle IM M) → (Fin n → M) :=
    Pi.map fun _ ↦ (TotalSpace.proj : CotangentBundle IM M → M)
  have hproj : ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ))
      (ModelWithCorners.pi fun _ : Fin n ↦ IM) ∞ projPi :=
    ContMDiff.piMap fun _ ↦
      Bundle.contMDiff_proj (fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ)
  have hcomp : projPi ∘ piGeneratingSection IM n V₀ F = (Subtype.val : V₀ → Fin n → M) := rfl
  have hemb : IsEmbedding (piGeneratingSection IM n V₀ F) :=
    IsEmbedding.of_comp (contMDiff_piGeneratingSection n V₀ F).continuous hproj.continuous
      (hcomp ▸ IsEmbedding.subtypeVal)
  have himm : Manifold.IsImmersion (ModelWithCorners.pi fun _ : Fin n ↦ IM)
      (ModelWithCorners.pi fun _ : Fin n ↦ IM.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (piGeneratingSection IM n V₀ F) := by
    refine (contMDiff_piGeneratingSection n V₀ F).isImmersion_of_injective_mfderiv
      one_le_smooth fun x ↦ ?_
    have hinj : Injective (mfderiv (ModelWithCorners.pi fun _ : Fin n ↦ IM)
        (ModelWithCorners.pi fun _ : Fin n ↦ IM) (projPi ∘ piGeneratingSection IM n V₀ F) x) := by
      rw [hcomp, Manifold.mfderiv_subtype_val]
      exact (Manifold.tangentSpaceOpenEquiv x).injective
    rw [mfderiv_comp x (hproj.mdifferentiableAt smooth_ne_zero)
      ((contMDiff_piGeneratingSection n V₀ F).mdifferentiableAt smooth_ne_zero),
      ContinuousLinearMap.coe_comp] at hinj
    exact Injective.of_comp hinj
  exact ⟨himm, hemb⟩

/-- `piGeneratingSection IM n V₀ F` is an exact Lagrangian map for `Cotangent.piLiouvilleForm`
and `Cotangent.piSymplecticForm` with primitive `F`. -/
theorem isExactLagrangianMap_piGeneratingSection [IM.Boundaryless] [FiniteDimensional ℝ EM]
    (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯) :
    (Cotangent.isSymplectic_piSymplecticForm IM M n).isNondegenerate.IsExactLagrangianMap
      (ModelWithCorners.pi fun _ : Fin n ↦ IM) (Cotangent.piLiouvilleForm IM M n)
      (piGeneratingSection IM n V₀ F) F := by
  have hemb := isSmoothEmbedding_piGeneratingSection (IM := IM) n V₀ F
  have hdim : 2 * Module.finrank ℝ (Fin n → EM) =
      Module.finrank ℝ (Fin n → EM × (EM →L[ℝ] ℝ)) := by
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_prod, ContinuousLinearMap.dual_finrank_eq]
    ring
  rw [SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_iff_of_finrank
    (Cotangent.piSymplecticForm_eq_neg_mextDerivₗ IM M n) (contMDiff_piGeneratingSection n V₀ F)
    (hemb.isImmersion.mfderiv_injective smooth_ne_zero) hdim]
  refine ⟨F.contMDiff, ?_⟩
  have hp := congrArg Subtype.val (mpullback_piGeneratingSection_piLiouvilleForm (IM := IM) n V₀ F)
  simpa only [SmoothForm.coe_mpullback, mextDerivₗ_apply] using hp

/-- `piGeneratingSection IM n V₀ F` is a smooth Lagrangian embedding into
$(\mathrm{Fin}\,n \to T^\ast M, \omega_{T^\ast M}^{\oplus n})$. -/
theorem isLagrangianEmbedding_piGeneratingSection [IM.Boundaryless] [FiniteDimensional ℝ EM]
    (n : ℕ) (V₀ : Opens (Fin n → M))
    (F : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₀; ℝ⟯) :
    (Cotangent.isSymplectic_piSymplecticForm IM M n).isNondegenerate.IsLagrangianEmbedding
      (ModelWithCorners.pi fun _ : Fin n ↦ IM) (piGeneratingSection IM n V₀ F) := by
  have hemb := isSmoothEmbedding_piGeneratingSection (IM := IM) n V₀ F
  let hnd := (Cotangent.isSymplectic_piSymplecticForm IM M n).isNondegenerate
  exact (hnd.isLagrangianEmbedding_iff_of_isSmoothEmbedding hemb).2
    (isExactLagrangianMap_piGeneratingSection n V₀ F).isLagrangianMap

/-- **Germ uniqueness of cotangent generating functions around the diagonal.** If
$V_1, V_2 \subseteq M^n$ are open neighborhoods of the diagonal
$M_n = \{k \mapsto a \mid a \in M\}$, $F_1, F_2$ vanish along $M_n$, the zero-section diagonal
$\{k \mapsto 0_a \mid a \in M\}$ lies in $\mathrm{range}(s_{F_1})$ and in an open set
$\mathcal{W} \subseteq (T^\ast M)^n$, and
$\mathrm{range}(s_{F_1}) \cap \mathcal{W} = \mathrm{range}(s_{F_2}) \cap \mathcal{W}$, then there
exists an open neighborhood $V_{12} \subseteq V_1 \cap V_2$ of $M_n$ on which $F_1$ and $F_2$
coincide. -/
theorem exists_opens_eq_of_piGeneratingSection_eq (n : ℕ)
    {V₁ V₂ : Opens (Fin n → M)}
    (hV₁ : range (fun a : M ↦ fun _ : Fin n ↦ a) ⊆ (V₁ : Set (Fin n → M)))
    (hV₂ : range (fun a : M ↦ fun _ : Fin n ↦ a) ⊆ (V₂ : Set (Fin n → M)))
    (F₁ : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₁; ℝ⟯)
    (F₂ : C^∞⟮ModelWithCorners.pi fun _ : Fin n ↦ IM, V₂; ℝ⟯)
    (hF₁_diag : ∀ a : M, F₁ ⟨fun _ ↦ a, hV₁ ⟨a, rfl⟩⟩ = 0)
    (hF₂_diag : ∀ a : M, F₂ ⟨fun _ ↦ a, hV₂ ⟨a, rfl⟩⟩ = 0)
    {𝒲 : Opens (Fin n → CotangentBundle IM M)}
    (h𝒲 : range (fun a : M ↦ fun _ : Fin n ↦
        zeroSection (EM →L[ℝ] ℝ) (fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ) a) ⊆
      (𝒲 : Set (Fin n → CotangentBundle IM M)))
    (hzero_range : range (fun a : M ↦ fun _ : Fin n ↦
        zeroSection (EM →L[ℝ] ℝ) (fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ) a) ⊆
      range (piGeneratingSection IM n V₁ F₁))
    (hrange : range (piGeneratingSection IM n V₁ F₁) ∩ (𝒲 : Set _) =
      range (piGeneratingSection IM n V₂ F₂) ∩ (𝒲 : Set _)) :
    ∃ V₁₂ : Opens (Fin n → M),
      range (fun a : M ↦ fun _ : Fin n ↦ a) ⊆ (V₁₂ : Set (Fin n → M)) ∧
      (∃ h₁ : V₁₂ ≤ V₁, ∃ h₂ : V₁₂ ≤ V₂,
        ∀ x : V₁₂, F₁ (Opens.inclusion h₁ x) = F₂ (Opens.inclusion h₂ x)) := by
  let IM_pi := ModelWithCorners.pi fun _ : Fin n ↦ IM
  let s₁ := piGeneratingSection IM n V₁ F₁
  let s₂ := piGeneratingSection IM n V₂ F₂
  have hs₁_cont : Continuous s₁ := (contMDiff_piGeneratingSection (IM := IM) n V₁ F₁).continuous
  have hs₂_cont : Continuous s₂ := (contMDiff_piGeneratingSection (IM := IM) n V₂ F₂).continuous
  let W₁_set : Set (Fin n → M) := Subtype.val '' (s₁ ⁻¹' (𝒲 : Set _))
  let W₂_set : Set (Fin n → M) := Subtype.val '' (s₂ ⁻¹' (𝒲 : Set _))
  have hW₁_open : IsOpen W₁_set := V₁.isOpen.isOpenMap_subtype_val _ (𝒲.isOpen.preimage hs₁_cont)
  have hW₂_open : IsOpen W₂_set := V₂.isOpen.isOpenMap_subtype_val _ (𝒲.isOpen.preimage hs₂_cont)
  let W₀ : Opens (Fin n → M) := ⟨W₁_set ∩ W₂_set, hW₁_open.inter hW₂_open⟩
  have hW₀_le₁ : W₀ ≤ V₁ := by rintro x ⟨⟨y, _, rfl⟩, _⟩; exact y.2
  have hW₀_le₂ : W₀ ≤ V₂ := by rintro x ⟨_, ⟨y, _, rfl⟩⟩; exact y.2
  have hdiag_W₀ : ∀ a : M, (fun _ : Fin n ↦ a) ∈ W₀ := by
    intro a
    let z_a : Fin n → CotangentBundle IM M :=
      fun _ ↦ zeroSection (EM →L[ℝ] ℝ) (fun y : M ↦ TangentSpace IM y →L[ℝ] ℝ) a
    have hzW : z_a ∈ (𝒲 : Set _) := h𝒲 ⟨a, rfl⟩
    have hz1 : z_a ∈ range s₁ ∩ (𝒲 : Set _) := ⟨hzero_range ⟨a, rfl⟩, hzW⟩
    have hz2 : z_a ∈ range s₂ ∩ (𝒲 : Set _) := hrange ▸ hz1
    obtain ⟨y₁, hy₁⟩ := hz1.1
    obtain ⟨y₂, hy₂⟩ := hz2.1
    have hy₁_eq : y₁ = ⟨fun _ ↦ a, hV₁ ⟨a, rfl⟩⟩ := by
      ext k
      simpa [s₁, z_a] using congrArg (fun α : Fin n → CotangentBundle IM M ↦ (α k).proj) hy₁
    have hy₂_eq : y₂ = ⟨fun _ ↦ a, hV₂ ⟨a, rfl⟩⟩ := by
      ext k
      simpa [s₂, z_a] using congrArg (fun α : Fin n → CotangentBundle IM M ↦ (α k).proj) hy₂
    subst hy₁_eq; subst hy₂_eq
    exact ⟨⟨_, hy₁.symm ▸ hzW, rfl⟩, ⟨_, hy₂.symm ▸ hzW, rfl⟩⟩
  have hs_eq_on_W₀ : ∀ x : W₀,
      s₁ (Opens.inclusion hW₀_le₁ x) = s₂ (Opens.inclusion hW₀_le₂ x) := by
    intro x
    obtain ⟨⟨x₁, hx₁W, hx₁_eq⟩, ⟨x₂, hx₂W, hx₂_eq⟩⟩ := x.2
    have hx₁_inc : x₁ = Opens.inclusion hW₀_le₁ x := Subtype.ext hx₁_eq
    subst hx₁_inc
    have hmem1 : s₁ (Opens.inclusion hW₀_le₁ x) ∈ range s₁ ∩ (𝒲 : Set _) :=
      ⟨mem_range_self _, hx₁W⟩
    rw [hrange] at hmem1
    obtain ⟨y₂, hy₂⟩ := hmem1.1
    have hy₂_inc : y₂ = Opens.inclusion hW₀_le₂ x := by
      ext k
      have hp := congrArg (fun α : Fin n → CotangentBundle IM M ↦ (α k).proj) hy₂
      simpa [s₁, s₂] using hp
    exact (hy₂_inc ▸ hy₂).symm
  let f₁ : W₀ → ℝ := F₁ ∘ Opens.inclusion hW₀_le₁
  let f₂ : W₀ → ℝ := F₂ ∘ Opens.inclusion hW₀_le₂
  let g : W₀ → ℝ := fun x ↦ f₁ x - f₂ x
  have hg_smooth : ContMDiff IM_pi 𝓘(ℝ, ℝ) ∞ g :=
    (F₁.contMDiff.comp (contMDiff_inclusion hW₀_le₁)).sub
      (F₂.contMDiff.comp (contMDiff_inclusion hW₀_le₂))
  have hg_d0 : mextDeriv (RoughForm.ofFunction IM_pi g) = 0 := by
    have hp₁ := congrArg (SmoothForm.mpullback (Opens.inclusion hW₀_le₁)
      (contMDiff_inclusion hW₀_le₁))
      (mpullback_piGeneratingSection_piLiouvilleForm (IM := IM) n V₁ F₁)
    have hp₂ := congrArg (SmoothForm.mpullback (Opens.inclusion hW₀_le₂)
      (contMDiff_inclusion hW₀_le₂))
      (mpullback_piGeneratingSection_piLiouvilleForm (IM := IM) n V₂ F₂)
    rw [← LinearMap.comp_apply, ← SmoothForm.mpullback_comp] at hp₁ hp₂
    have hs_comp : s₁ ∘ Opens.inclusion hW₀_le₁ = s₂ ∘ Opens.inclusion hW₀_le₂ :=
      funext hs_eq_on_W₀
    have hlhs : SmoothForm.mpullback (s₁ ∘ Opens.inclusion hW₀_le₁)
        ((contMDiff_piGeneratingSection n V₁ F₁).comp (contMDiff_inclusion hW₀_le₁))
        (Cotangent.piLiouvilleForm IM M n) =
      SmoothForm.mpullback (s₂ ∘ Opens.inclusion hW₀_le₂)
        ((contMDiff_piGeneratingSection n V₂ F₂).comp (contMDiff_inclusion hW₀_le₂))
        (Cotangent.piLiouvilleForm IM M n) := by
      apply Subtype.ext
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, hs_comp]
    have hrhs := hp₁.symm.trans (hlhs.trans hp₂)
    have hrhs_coe := congrArg Subtype.val hrhs
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mextDerivₗ_apply, mextDerivₗ_apply,
      mpullback_mextDeriv_ofFunction
        ((contMDiff_inclusion hW₀_le₁).mdifferentiable smooth_ne_zero)
        (F₁.contMDiff.mdifferentiable smooth_ne_zero),
      mpullback_mextDeriv_ofFunction
        ((contMDiff_inclusion hW₀_le₂).mdifferentiable smooth_ne_zero)
        (F₂.contMDiff.mdifferentiable smooth_ne_zero)] at hrhs_coe
    change mextDeriv (RoughForm.ofFunction IM_pi f₁) =
      mextDeriv (RoughForm.ofFunction IM_pi f₂) at hrhs_coe
    have hsub : g = f₁ + (-f₂) := by funext x; simp [g, sub_eq_add_neg]
    have hneg : mextDeriv (RoughForm.ofFunction IM_pi (-f₂)) =
        -mextDeriv (RoughForm.ofFunction IM_pi f₂) := by
      funext x; ext v
      simp [mextDeriv_ofFunction, mvfderiv_apply_eq_mfderiv_apply]
    have hf₁_diff : MDifferentiable IM_pi 𝓘(ℝ, ℝ) f₁ :=
      (F₁.contMDiff.comp (contMDiff_inclusion hW₀_le₁)).mdifferentiable smooth_ne_zero
    have hf₂_neg_diff : MDifferentiable IM_pi 𝓘(ℝ, ℝ) (-f₂) :=
      (F₂.contMDiff.comp (contMDiff_inclusion hW₀_le₂)).neg.mdifferentiable smooth_ne_zero
    rw [hsub, mextDeriv_ofFunction_add hf₁_diff hf₂_neg_diff, hneg, hrhs_coe, add_neg_cancel]
  have hg_lc : IsLocallyConstant g :=
    (mextDeriv_ofFunction_eq_zero_iff (hg_smooth.mdifferentiable smooth_ne_zero)).1 hg_d0
  let V₁₂ : Opens (Fin n → M) :=
    ⟨Subtype.val '' (g ⁻¹' ({0} : Set ℝ)), W₀.isOpen.isOpenMap_subtype_val _ (hg_lc {0})⟩
  have hV₁₂_le₀ : V₁₂ ≤ W₀ := by rintro x ⟨y, _, rfl⟩; exact y.2
  refine ⟨V₁₂, ?_, hV₁₂_le₀.trans hW₀_le₁, hV₁₂_le₀.trans hW₀_le₂, ?_⟩
  · rintro _ ⟨a, rfl⟩
    refine ⟨⟨fun _ ↦ a, hdiag_W₀ a⟩, ?_, rfl⟩
    change F₁ ⟨fun _ ↦ a, hV₁ ⟨a, rfl⟩⟩ - F₂ ⟨fun _ ↦ a, hV₂ ⟨a, rfl⟩⟩ = 0
    rw [hF₁_diag a, hF₂_diag a, sub_self]
  · intro x
    obtain ⟨y, hy0, hyx⟩ := x.2
    have hgy : g y = 0 := hy0
    have hy_eq : F₁ (Opens.inclusion hW₀_le₁ y) = F₂ (Opens.inclusion hW₀_le₂ y) :=
      sub_eq_zero.1 hgy
    have hinc1 : Opens.inclusion (hV₁₂_le₀.trans hW₀_le₁) x = Opens.inclusion hW₀_le₁ y :=
      Subtype.ext hyx.symm
    have hinc2 : Opens.inclusion (hV₁₂_le₀.trans hW₀_le₂) x = Opens.inclusion hW₀_le₂ y :=
      Subtype.ext hyx.symm
    rw [hinc1, hinc2, hy_eq]

end GeneratingSection

end SymplecticGroupoid
