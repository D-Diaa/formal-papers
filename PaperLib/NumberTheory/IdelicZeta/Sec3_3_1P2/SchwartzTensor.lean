module

public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct
public import PaperLib.NumberTheory.LocalField.FourierPlancherel
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Tensor-Product Factorization of $S$-Local Schwartz Spaces and Zeta Functionals

Archimedean completed tensor-product factorization, non-Archimedean algebraic tensor-product
spanning and factorization, and combined $S$-local tensor-product factorization on
$\mathcal{S}(\mathbb{A}_{F,S}) \simeq \mathcal{S}(\mathbb{A}_{F,S_\infty}) \otimes_{\mathbb{C}}
C_c^\infty(\prod_{v \in S_f} F_v)$ for a number field $F$ and finite place set $S_f$, with a
concrete non-vacuous instantiation on $\mathbb{Q}$ using the local Tate zeta functional at $v = 2$.

## Main declarations

* `NumberField.IdelicZeta.piSchwartzProd`, `NumberField.IdelicZeta.piCompletedTensorFunctional`,
  `NumberField.IdelicZeta.dense_span_range_piSchwartzProd`: pure tensors and completed projective
  tensor functionals on finite products of finite-dimensional real normed spaces.
* `NumberField.IdelicZeta.mixedPureTensor`,
  `NumberField.IdelicZeta.mixedCompletedTensorFunctional`,
  `NumberField.IdelicZeta.eq_mixedCompletedTensorFunctional_of_pureTensor`,
  `NumberField.IdelicZeta.eq_mixedCompletedTensorFunctional_of_funcEq`: Archimedean pure-tensor
  density, completed tensor factorization, and functional-equation propagation on `mixedSpace F`.
* `NumberField.IdelicZeta.nonarchPiTensor`, `NumberField.IdelicZeta.nonarchPiTensorFunctional`,
  `NumberField.IdelicZeta.span_range_nonarchPiTensor_eq_top`: algebraic tensor spanning and
  factorization on finite products of nonarchimedean local fields.
* `NumberField.IdelicZeta.SLocalSchwartz`, `NumberField.IdelicZeta.sLocalTensorFunctional`,
  `NumberField.IdelicZeta.eq_sLocalCompletedTensorFunctional_of_pureTensor`: combined $S$-local
  Schwartz space and tensor-product functional uniqueness.
-/

public section

open Filter IsDedekindDomain LocallyConvex MeasureTheory NumberField.mixedEmbedding Set Topology
  ValuativeRel
open scoped BigOperators NNReal NumberField Pointwise SchwartzMap TensorProduct

namespace NumberField.IdelicZeta

attribute [local instance] Classical.propDecidable

/-! ### Part 1: Archimedean Finite-Product Schwartz Spaces & Completed Tensor Functionals -/

private noncomputable def compCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) : 𝓢(F, ℂ) ≃L[ℂ] 𝓢(E, ℂ) where
  toLinearMap := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).toLinearMap
  invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm
  left_inv _ := by ext _; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  right_inv _ := by ext _; simp [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e).continuous
  continuous_invFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm).continuous

private lemma dense_span_of_compCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (s : Set 𝓢(F, ℂ)) {t : Set 𝓢(E, ℂ)}
    (hs : Dense (Submodule.span ℂ s : Set 𝓢(F, ℂ))) (hmem : ∀ f ∈ s, compCLE e f ∈ t) :
    Dense (Submodule.span ℂ t : Set 𝓢(E, ℂ)) :=
  ((compCLE e).surjective.denseRange.dense_image (compCLE e).continuous hs).mono <| by
    rintro _ ⟨g, hg, rfl⟩
    exact Submodule.span_induction (fun _ hf ↦ Submodule.subset_span (hmem _ hf)) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
      (fun c _ _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) hg

/-- Continuous linear evaluation functional `f ↦ f 0` on a complex Schwartz space `𝓢(E, ℂ)`. -/
noncomputable def evalZeroCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    𝓢(E, ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.mk ⟨⟨fun f ↦ f 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ <|
    WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ E ℂ) (norm_withSeminorms ℂ ℂ)
      _ fun _ ↦ ⟨{(0, 0)}, 1, Seminorm.le_def.2 fun f ↦ by
        rw [Finset.sup_singleton, one_smul]
        change ‖f 0‖ ≤ SchwartzMap.seminorm ℂ 0 0 f; simpa using f.le_seminorm ℂ 0 0 0⟩

private def piFinSuccHomeomorph {n : ℕ} (K : Fin (n + 1) → Type*) [∀ i, TopologicalSpace (K i)] :
    (∀ i : Fin (n + 1), K i) ≃ₜ K 0 × (∀ i : Fin n, K i.succ) where
  toFun x := (x 0, fun i ↦ x i.succ); invFun p := Fin.cons p.1 p.2
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl (funext fun _ ↦ rfl)
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun := continuous_pi fun i ↦
    Fin.cases continuous_fst (fun j ↦ (continuous_apply j).comp continuous_snd) i

private noncomputable def piFinSuccCLE {n : ℕ} (E : Fin (n + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] :
    (∀ i : Fin (n + 1), E i) ≃L[ℝ] (E 0 × (∀ i : Fin n, E i.succ)) where
  __ := piFinSuccHomeomorph E
  map_add' _ _ := Prod.ext rfl (funext fun _ ↦ rfl)
  map_smul' _ _ := Prod.ext rfl (funext fun _ ↦ rfl)

private noncomputable def finPiSchwartzProd :
    ∀ {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)],
      (∀ i, 𝓢(E i, ℂ)) → 𝓢(∀ i, E i, ℂ)
  | 0, E, _, _, _ => ⟨fun _ ↦ 1, contDiff_const, fun k m ↦
      ⟨‖iteratedFDeriv ℝ m (fun _ : ∀ i : Fin 0, E i ↦ (1 : ℂ)) 0‖, fun x ↦ by
        rw [Subsingleton.elim x 0]; rcases k with _ | k <;> simp [zero_pow]⟩⟩
  | _ + 1, E, _, _, f =>
      compCLE (piFinSuccCLE E) (SchwartzMap.prodMul (f 0) (finPiSchwartzProd fun i ↦ f i.succ))

private theorem finPiSchwartzProd_apply :
    ∀ {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
      (f : ∀ i, 𝓢(E i, ℂ)) (x : ∀ i, E i), finPiSchwartzProd f x = ∏ i, f i (x i)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, f, x => by
      change SchwartzMap.prodMul (f 0) (finPiSchwartzProd fun i ↦ f i.succ) (x 0, _) = _
      rw [SchwartzMap.prodMul_apply, finPiSchwartzProd_apply, Fin.prod_univ_succ]

private noncomputable def toEuclideanCLE (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm).toContinuousLinearEquiv

private noncomputable def prodToAddEuclidCLE (m n : ℕ) :
    (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.append (WithLp.ofLp p.1) (WithLp.ofLp p.2))
      invFun := fun (x : EuclideanSpace ℝ (Fin (m + n))) ↦
        (WithLp.toLp 2 fun i ↦ x (Fin.castAdd n i), WithLp.toLp 2 fun j ↦ x (Fin.natAdd m j))
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun _ ↦ by ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
      map_add' := fun _ _ ↦ by ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
      map_smul' := fun _ _ ↦ by ext k; exact Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k }

private noncomputable def liftCompletedProjectiveTensorFunctional {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (S : E →L[ℂ] ℂ) (T : F →L[ℂ] ℂ) : CompletedProjectiveTensor ℂ E F →L[ℂ] ℂ := by
  let B := (LinearMap.mul ℂ ℂ).compl₁₂ S.toLinearMap T.toLinearMap
  let f₀ := (TensorProduct.lift B).comp (ProjectiveTensor.equiv ℂ E F).toLinearMap
  exact (ContinuousLinearMap.mk f₀ <| WithSeminorms.continuous_of_isBounded
    (ProjectiveTensor.withSeminorms (𝕜 := ℂ) (E := E) (F := F)) (norm_withSeminorms ℂ ℂ) f₀
    fun _ ↦ ⟨{(⟨(normSeminorm ℂ ℂ).comp S.toLinearMap, continuous_norm.comp S.continuous⟩,
      ⟨(normSeminorm ℂ ℂ).comp T.toLinearMap, continuous_norm.comp T.continuous⟩)}, 1, by
      rw [Finset.sup_singleton, one_smul]; refine Seminorm.le_def.2 fun u ↦ ?_
      have hle := Seminorm.apply_lift_le_mul_projectiveTensor (C := 1)
        ((normSeminorm ℂ ℂ).comp S.toLinearMap) ((normSeminorm ℂ ℂ).comp T.toLinearMap)
        (normSeminorm ℂ ℂ) B (fun x y ↦ by simp [B]) u.toTensorProduct
      rwa [one_mul] at hle⟩).fromCompletion

/-- Binary completed tensor product of continuous linear functionals on `𝓢(D, ℂ)` and `𝓢(E, ℂ)`. -/
noncomputable def prodCompletedTensorFunctional {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : 𝓢(D, ℂ) →L[ℂ] ℂ) (T : 𝓢(E, ℂ) →L[ℂ] ℂ) : 𝓢(D × E, ℂ) →L[ℂ] ℂ :=
  let m := Module.finrank ℝ D; let n := Module.finrank ℝ E
  let eD := toEuclideanCLE D; let eE := toEuclideanCLE E
  (liftCompletedProjectiveTensorFunctional (S.comp (compCLE eD).toContinuousLinearMap)
    (T.comp (compCLE eE).toContinuousLinearMap)).comp
      (((SchwartzMap.completedProjectiveTensorCLE m n).symm.toContinuousLinearMap).comp
        (compCLE ((eD.prodCongr eE).trans (prodToAddEuclidCLE m n))).symm.toContinuousLinearMap)

/-- Evaluation of `prodCompletedTensorFunctional S T` on `SchwartzMap.prodMul f g`. -/
@[simp]
theorem prodCompletedTensorFunctional_prodMul {D E : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : 𝓢(D, ℂ) →L[ℂ] ℂ) (T : 𝓢(E, ℂ) →L[ℂ] ℂ) (f : 𝓢(D, ℂ)) (g : 𝓢(E, ℂ)) :
    prodCompletedTensorFunctional S T (SchwartzMap.prodMul f g) = S f * T g := by
  let m := Module.finrank ℝ D; let n := Module.finrank ℝ E
  let eD := toEuclideanCLE D; let eE := toEuclideanCLE E
  let eDE := (eD.prodCongr eE).trans (prodToAddEuclidCLE m n)
  let f' := (compCLE eD).symm f; let g' := (compCLE eE).symm g
  have hsplit : (compCLE eDE).symm (SchwartzMap.prodMul f g) =
      SchwartzMap.completedProjectiveTensorCLE m n
        (CompletedProjectiveTensor.tmul ℂ _ _ f' g') := by
    rw [SchwartzMap.completedProjectiveTensorCLE_tmul]
    apply (compCLE eDE).injective; rw [ContinuousLinearEquiv.apply_symm_apply]; ext ⟨x, y⟩
    rw [SchwartzMap.prodMul_apply]; change f x * g y = SchwartzMap.tensorMul f' g' (eDE (x, y))
    rw [SchwartzMap.tensorMul_apply,
      show (WithLp.toLp 2 fun i : Fin m ↦ (eDE (x, y)) (Fin.castAdd n i)) = eD x by
        ext i; simp [eDE, prodToAddEuclidCLE],
      show (WithLp.toLp 2 fun j : Fin n ↦ (eDE (x, y)) (Fin.natAdd m j)) = eE y by
        ext j; simp [eDE, prodToAddEuclidCLE]]
    change f x * g y = f (eD.symm (eD x)) * g (eE.symm (eE y))
    rw [eD.symm_apply_apply, eE.symm_apply_apply]
  change liftCompletedProjectiveTensorFunctional _ _
    ((SchwartzMap.completedProjectiveTensorCLE m n).symm ((compCLE eDE).symm _)) = _
  rw [hsplit, ContinuousLinearEquiv.symm_apply_apply]
  simp [liftCompletedProjectiveTensorFunctional, CompletedProjectiveTensor.tmul_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, f', g', eD, eE]

private noncomputable def finPiCompletedTensorFunctional :
    ∀ {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)]
      [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)],
      (∀ i, 𝓢(E i, ℂ) →L[ℂ] ℂ) → (𝓢(∀ i, E i, ℂ) →L[ℂ] ℂ)
  | 0, E, _, _, _, _ => evalZeroCLM (∀ i : Fin 0, E i)
  | _ + 1, E, _, _, _, T =>
      (prodCompletedTensorFunctional (T 0) (finPiCompletedTensorFunctional fun i ↦ T i.succ)).comp
        (compCLE (piFinSuccCLE E)).symm.toContinuousLinearMap

private theorem finPiCompletedTensorFunctional_finPiSchwartzProd :
    ∀ {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)]
      [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      (T : ∀ i, 𝓢(E i, ℂ) →L[ℂ] ℂ) (f : ∀ i, 𝓢(E i, ℂ)),
      finPiCompletedTensorFunctional T (finPiSchwartzProd f) = ∏ i, T i (f i)
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, E, _, _, _, T, f => by
      change prodCompletedTensorFunctional (T 0) _ ((compCLE (piFinSuccCLE E)).symm
        (compCLE (piFinSuccCLE E) (SchwartzMap.prodMul (f 0) _))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply, prodCompletedTensorFunctional_prodMul,
        finPiCompletedTensorFunctional_finPiSchwartzProd, Fin.prod_univ_succ]

section PiSchwartz
variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- Pure tensor product `x ↦ ∏ᶠ i, f i (x i)` of a finite family of complex Schwartz functions. -/
noncomputable def piSchwartzProd (f : ∀ i, 𝓢(E i, ℂ)) : 𝓢(∀ i, E i, ℂ) :=
  let e := Fintype.equivFin ι
  compCLE (ContinuousLinearEquiv.piCongrLeft ℝ E e.symm).symm
    (finPiSchwartzProd fun j ↦ f (e.symm j))

/-- Pointwise evaluation of `piSchwartzProd` as a `finprod`. -/
@[simp]
theorem piSchwartzProd_apply (f : ∀ i, 𝓢(E i, ℂ)) (x : ∀ i, E i) :
    piSchwartzProd f x = ∏ᶠ i, f i (x i) := by
  let e := Fintype.equivFin ι
  change finPiSchwartzProd (fun j ↦ f (e.symm j)) (fun j ↦ x (e.symm j)) = _
  rw [finPiSchwartzProd_apply, finprod_eq_prod_of_fintype]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

/-- Pointwise evaluation of `piSchwartzProd` as a `Finset.prod`. -/
theorem piSchwartzProd_apply_prod (f : ∀ i, 𝓢(E i, ℂ)) (x : ∀ i, E i) :
    piSchwartzProd f x = ∏ i, f i (x i) := by
  rw [piSchwartzProd_apply, finprod_eq_prod_of_fintype]

/-- The linear span of pure tensors `piSchwartzProd f` is dense in `𝓢(∀ i, E i, ℂ)`. -/
theorem dense_span_range_piSchwartzProd [∀ i, FiniteDimensional ℝ (E i)] :
    Dense (Submodule.span ℂ (Set.range (piSchwartzProd (E := E))) : Set 𝓢(∀ i, E i, ℂ)) := by
  let d i := Module.finrank ℝ (E i); let e i := toEuclideanCLE (E i)
  let σ := Fintype.equivFin (Σ i : ι, Fin (d i)); let N := Fintype.card (Σ i : ι, Fin (d i))
  let eAll : (∀ i, E i) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x ↦ WithLp.toLp 2 fun k ↦ e (σ.symm k).1 (x (σ.symm k).1) (σ.symm k).2
        invFun := fun (y : EuclideanSpace ℝ (Fin N)) i ↦
          (e i).symm (WithLp.toLp 2 fun j ↦ y (σ ⟨i, j⟩))
        left_inv := fun x ↦ funext fun i ↦ (e i).injective <| by
          rw [(e i).apply_symm_apply]; ext j; dsimp only; rw [σ.symm_apply_apply]
        right_inv := fun _ ↦ by
          ext k; simp only [ContinuousLinearEquiv.apply_symm_apply]
          rw [Sigma.eta, σ.apply_symm_apply]
        map_add' := fun _ _ ↦ by ext _; simp
        map_smul' := fun _ _ ↦ by ext _; simp }
  refine dense_span_of_compCLE eAll (Set.range (SchwartzMap.hermitePiSchwartz N)) (fun f ↦
    mem_closure_of_tendsto (SchwartzMap.hasSum_hermite_expansion f) <|
      .of_forall fun _ ↦ Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)) ?_
  rintro _ ⟨α, rfl⟩
  refine ⟨fun i ↦ compCLE (e i) (SchwartzMap.hermitePiSchwartz (d i) (fun j ↦ α (σ ⟨i, j⟩))), ?_⟩
  ext x; rw [piSchwartzProd_apply_prod]
  change ∏ i, SchwartzMap.hermitePiSchwartz (d i) (fun j ↦ α (σ ⟨i, j⟩)) (e i (x i)) =
    SchwartzMap.hermitePiSchwartz N α (eAll x)
  simp_rw [SchwartzMap.hermitePiSchwartz_apply]
  rw [← Fintype.prod_sigma (f := fun p : Σ i : ι, Fin (d i) ↦
    (TauCeti.hermiteFunction (α (σ p)) (e p.1 (x p.1) p.2) : ℂ))]
  exact (Fintype.prod_equiv σ.symm _ _ fun k ↦ by rw [Equiv.apply_symm_apply]; rfl).symm

/-- Two continuous linear functionals on `𝓢(∀ i, E i, ℂ)` agree if they agree on pure tensors. -/
theorem continuousLinearMap_ext_piSchwartzProd [∀ i, FiniteDimensional ℝ (E i)]
    {T₁ T₂ : 𝓢(∀ i, E i, ℂ) →L[ℂ] ℂ}
    (h : ∀ f, T₁ (piSchwartzProd f) = T₂ (piSchwartzProd f)) : T₁ = T₂ :=
  ContinuousLinearMap.ext_on (dense_span_range_piSchwartzProd (E := E)) fun _ ⟨f, hf⟩ ↦ hf ▸ h f

/-- Completed tensor-product functional on `𝓢(∀ i, E i, ℂ)` for a finite family `T`. -/
noncomputable def piCompletedTensorFunctional [∀ i, FiniteDimensional ℝ (E i)]
    (T : ∀ i, 𝓢(E i, ℂ) →L[ℂ] ℂ) : 𝓢(∀ i, E i, ℂ) →L[ℂ] ℂ :=
  let e := Fintype.equivFin ι
  (finPiCompletedTensorFunctional fun j ↦ T (e.symm j)).comp
    (compCLE (ContinuousLinearEquiv.piCongrLeft ℝ E e.symm).symm).symm.toContinuousLinearMap

/-- Evaluation of `piCompletedTensorFunctional T` on pure tensors `piSchwartzProd f`. -/
@[simp]
theorem piCompletedTensorFunctional_piSchwartzProd [∀ i, FiniteDimensional ℝ (E i)]
    (T : ∀ i, 𝓢(E i, ℂ) →L[ℂ] ℂ) (f : ∀ i, 𝓢(E i, ℂ)) :
    piCompletedTensorFunctional T (piSchwartzProd f) = ∏ᶠ i, T i (f i) := by
  let e := Fintype.equivFin ι
  change finPiCompletedTensorFunctional _ ((compCLE _).symm (compCLE _ (finPiSchwartzProd _))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, finPiCompletedTensorFunctional_finPiSchwartzProd,
    finprod_eq_prod_of_fintype]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

/-- Evaluation of `piCompletedTensorFunctional T` as a `Finset.prod`. -/
theorem piCompletedTensorFunctional_piSchwartzProd_prod [∀ i, FiniteDimensional ℝ (E i)]
    (T : ∀ i, 𝓢(E i, ℂ) →L[ℂ] ℂ) (f : ∀ i, 𝓢(E i, ℂ)) :
    piCompletedTensorFunctional T (piSchwartzProd f) = ∏ i, T i (f i) := by
  rw [piCompletedTensorFunctional_piSchwartzProd, finprod_eq_prod_of_fintype]

/-- Uniqueness of the completed tensor-product functional on `𝓢(∀ i, E i, ℂ)`. -/
theorem eq_piCompletedTensorFunctional_of_piSchwartzProd [∀ i, FiniteDimensional ℝ (E i)]
    {Z : 𝓢(∀ i, E i, ℂ) →L[ℂ] ℂ} {T : ∀ i, 𝓢(E i, ℂ) →L[ℂ] ℂ}
    (h : ∀ f, Z (piSchwartzProd f) = ∏ᶠ i, T i (f i)) : Z = piCompletedTensorFunctional T :=
  continuousLinearMap_ext_piSchwartzProd fun f ↦
    (h f).trans (piCompletedTensorFunctional_piSchwartzProd T f).symm
end PiSchwartz

private abbrev MixedFactor (F : Type*) [Field F] :
    ({w : InfinitePlace F // w.IsReal} ⊕ {w : InfinitePlace F // w.IsComplex}) → Type
  | .inl _ => ℝ | .inr _ => ℂ

private noncomputable instance (F : Type*) [Field F] (i) :
    NormedAddCommGroup (MixedFactor F i) := by
  cases i <;> infer_instance

private noncomputable instance (F : Type*) [Field F] (i) : NormedSpace ℝ (MixedFactor F i) := by
  cases i <;> infer_instance

private instance (F : Type*) [Field F] (i) : FiniteDimensional ℝ (MixedFactor F i) := by
  cases i <;> infer_instance

section MixedSpaceSchwartz
variable {F : Type*} [Field F] [NumberField F]

/-- Pure tensor product of complex Schwartz functions at all real and complex places of `F`. -/
noncomputable def mixedPureTensor (fReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ)) : 𝓢(mixedSpace F, ℂ) :=
  SchwartzMap.prodMul (piSchwartzProd fReal) (piSchwartzProd fCplx)

/-- Pointwise evaluation of `mixedPureTensor`. -/
@[simp] theorem mixedPureTensor_apply (fReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ)) (x : mixedSpace F) :
    mixedPureTensor fReal fCplx x = (∏ᶠ w, fReal w (x.1 w)) * (∏ᶠ w, fCplx w (x.2 w)) := by
  simp [mixedPureTensor]

/-- The linear span of `mixedPureTensor fReal fCplx` is dense in `𝓢(mixedSpace F, ℂ)`. -/
theorem dense_span_range_mixedPureTensor :
    Dense (Submodule.span ℂ (Set.range fun p :
        ({w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ)) ×
        ({w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ)) ↦ mixedPureTensor p.1 p.2) :
      Set 𝓢(mixedSpace F, ℂ)) := by
  classical
  let eSum : mixedSpace F ≃L[ℝ] ∀ i, MixedFactor F i :=
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ _ _ (MixedFactor F)).symm
  refine dense_span_of_compCLE eSum (Set.range (piSchwartzProd (E := MixedFactor F)))
    (dense_span_range_piSchwartzProd (E := MixedFactor F)) ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨(fun w ↦ f (.inl w), fun w ↦ f (.inr w)), by
    ext x; have hr : compCLE eSum (piSchwartzProd f) x = piSchwartzProd f (eSum x) := rfl
    rw [mixedPureTensor_apply, hr, piSchwartzProd_apply_prod, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype, Fintype.prod_sum_type]; rfl⟩

/-- Continuous linear functionals on `𝓢(mixedSpace F, ℂ)` agree if they agree on pure tensors. -/
theorem continuousLinearMap_ext_mixedPureTensor {T₁ T₂ : 𝓢(mixedSpace F, ℂ) →L[ℂ] ℂ}
    (h : ∀ fReal fCplx, T₁ (mixedPureTensor fReal fCplx) = T₂ (mixedPureTensor fReal fCplx)) :
    T₁ = T₂ :=
  ContinuousLinearMap.ext_on (dense_span_range_mixedPureTensor (F := F)) fun _ ⟨p, hp⟩ ↦
    hp ▸ h p.1 p.2

/-- Completed tensor-product functional on `𝓢(mixedSpace F, ℂ)`. -/
noncomputable def mixedCompletedTensorFunctional
    (ZReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
    (ZCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ) →L[ℂ] ℂ) : 𝓢(mixedSpace F, ℂ) →L[ℂ] ℂ :=
  prodCompletedTensorFunctional
    (piCompletedTensorFunctional ZReal) (piCompletedTensorFunctional ZCplx)

/-- Evaluation of `mixedCompletedTensorFunctional` on an Archimedean pure tensor. -/
@[simp] theorem mixedCompletedTensorFunctional_mixedPureTensor
    (ZReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ) →L[ℂ] ℂ)
    (ZCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ) →L[ℂ] ℂ)
    (fReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ))
    (fCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ)) :
    mixedCompletedTensorFunctional ZReal ZCplx (mixedPureTensor fReal fCplx) =
      (∏ᶠ w, ZReal w (fReal w)) * (∏ᶠ w, ZCplx w (fCplx w)) := by
  simp [mixedCompletedTensorFunctional, mixedPureTensor]

/-- Uniqueness of the Archimedean completed tensor-product functional on `mixedSpace F`. -/
theorem eq_mixedCompletedTensorFunctional_of_pureTensor {ZInf : 𝓢(mixedSpace F, ℂ) →L[ℂ] ℂ}
    {ZReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ) →L[ℂ] ℂ}
    {ZCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ) →L[ℂ] ℂ}
    (h : ∀ fReal fCplx, ZInf (mixedPureTensor fReal fCplx) =
      (∏ᶠ w, ZReal w (fReal w)) * (∏ᶠ w, ZCplx w (fCplx w))) :
    ZInf = mixedCompletedTensorFunctional ZReal ZCplx :=
  continuousLinearMap_ext_mixedPureTensor fun fReal fCplx ↦
    (h fReal fCplx).trans (mixedCompletedTensorFunctional_mixedPureTensor ..).symm

/-- **Functional-equation dual half-plane propagation theorem**: local/global functional equations
with factorizing Fourier transforms propagate factorization from the dual half-plane. -/
theorem eq_mixedCompletedTensorFunctional_of_funcEq {ZInf ZInf' : 𝓢(mixedSpace F, ℂ) →L[ℂ] ℂ}
    {ZReal ZReal' : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ) →L[ℂ] ℂ}
    {ZCplx ZCplx' : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ) →L[ℂ] ℂ}
    {FInf : 𝓢(mixedSpace F, ℂ) → 𝓢(mixedSpace F, ℂ)}
    {FReal : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ)}
    {FCplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ) → 𝓢(ℂ, ℂ)}
    {ρReal : {w : InfinitePlace F // w.IsReal} → ℂ}
    {ρCplx : {w : InfinitePlace F // w.IsComplex} → ℂ}
    (hF : ∀ fReal fCplx, FInf (mixedPureTensor fReal fCplx) =
      mixedPureTensor (fun w ↦ FReal w (fReal w)) (fun w ↦ FCplx w (fCplx w)))
    (hInf : ∀ f, ZInf f = (∏ᶠ w, ρReal w) * (∏ᶠ w, ρCplx w) * ZInf' (FInf f))
    (hReal : ∀ w f, ZReal w f = ρReal w * ZReal' w (FReal w f))
    (hCplx : ∀ w f, ZCplx w f = ρCplx w * ZCplx' w (FCplx w f))
    (hDual : ∀ fReal fCplx, ZInf' (mixedPureTensor fReal fCplx) =
      (∏ᶠ w, ZReal' w (fReal w)) * (∏ᶠ w, ZCplx' w (fCplx w))) :
    ZInf = mixedCompletedTensorFunctional ZReal ZCplx :=
  eq_mixedCompletedTensorFunctional_of_pureTensor fun fReal fCplx ↦ by
    classical
    rw [hInf, hF, hDual]
    simp_rw [hReal, hCplx, finprod_eq_prod_of_fintype, Finset.prod_mul_distrib]
    ring
end MixedSpaceSchwartz

/-! ### Part 2: Non-Archimedean Finite-Product Schwartz--Bruhat Algebraic Tensor Factorization -/

private lemma isOpen_valuationBall {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℤ) : IsOpen (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact Valuation.isOpen_integer.smul₀ ((ϖ ^ n : Kˣ).ne_zero)

private lemma isCompact_valuationBall {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (n : ℤ) : IsCompact (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact (IsNonarchimedeanLocalField.isCompact_closedBall K 1).image (continuous_const_smul _)

private lemma valuationBall_antitone {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : Antitone (TauCeti.valuationBall K) :=
  fun _ _ hmn _ hx ↦ hx.elim Or.inl fun h ↦ Or.inr ((WithZero.exp_le_exp.mpr hmn).trans h)

private noncomputable def prodLocalSchwartzLM (X Y : Type*) [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] :
    TauCeti.localSchwartz X ⊗[ℂ] TauCeti.localSchwartz Y →ₗ[ℂ] TauCeti.localSchwartz (X × Y) :=
  TensorProduct.lift
    { toFun := fun f ↦
        { toFun := fun g ↦
            ⟨fun p ↦ (f : X → ℂ) p.1 * (g : Y → ℂ) p.2,
              (f.2.1.comp_continuous continuous_fst).mul (g.2.1.comp_continuous continuous_snd),
              HasCompactSupport.of_support_subset_isCompact (f.2.2.prod g.2.2) fun _ hp ↦
                ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
                  subset_tsupport _ (right_ne_zero_of_mul hp)⟩⟩
          map_add' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ Subtype.ext <| funext fun _ ↦ by
            simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun _ _ ↦ by ext _ _; exact add_mul _ _ _
      map_smul' := fun _ _ ↦ by ext _ _; simp [Pi.smul_apply, smul_eq_mul, mul_assoc] }

private theorem prodLocalSchwartzLM_injective (X Y : Type*) [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] : Function.Injective (prodLocalSchwartzLM X Y) := by
  classical
  rw [injective_iff_map_eq_zero]; let b := Module.Basis.ofVectorSpace ℂ (TauCeti.localSchwartz Y)
  intro u hu
  have hexp : ∃ (s : Finset _) (f : _ → TauCeti.localSchwartz X), u = ∑ k ∈ s, f k ⊗ₜ[ℂ] b k := by
    clear hu; induction u using TensorProduct.inductionOn with
    | tmul x y =>
        refine ⟨(b.repr y).support, fun k ↦ (b.repr y k) • x, ?_⟩
        conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (TensorProduct.smul_tmul _ _ _).symm
    | add _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨s₁, f₁, rfl⟩; rcases ih₂ with ⟨s₂, f₂, rfl⟩
        have hsub (t : Finset _) (g : _ → TauCeti.localSchwartz X) (ht : t ⊆ s₁ ∪ s₂) :
            ∑ k ∈ t, g k ⊗ₜ[ℂ] b k = ∑ k ∈ s₁ ∪ s₂, (if k ∈ t then g k else 0) ⊗ₜ[ℂ] b k :=
          (Finset.sum_congr rfl fun _ hk ↦ by simp [hk]).trans
            (Finset.sum_subset ht fun _ _ hk ↦ by simp [hk])
        refine ⟨s₁ ∪ s₂, fun k ↦ (if k ∈ s₁ then f₁ k else 0) + (if k ∈ s₂ then f₂ k else 0), ?_⟩
        simp_rw [TensorProduct.add_tmul, Finset.sum_add_distrib]
        exact congrArg₂ (· + ·) (hsub s₁ f₁ Finset.subset_union_left)
          (hsub s₂ f₂ Finset.subset_union_right)
  rcases hexp with ⟨s, f, rfl⟩
  have hzero (x : X) : ∑ k ∈ s, ((f k : X → ℂ) x) • b k = 0 := Subtype.ext <| funext fun y ↦ by
    have hpt : (prodLocalSchwartzLM X Y (∑ k ∈ s, f k ⊗ₜ[ℂ] b k) : X × Y → ℂ) (x, y) = 0 :=
      hu ▸ rfl
    rw [map_sum] at hpt
    simpa [prodLocalSchwartzLM, Submodule.coe_sum, Finset.sum_apply, smul_eq_mul] using hpt
  exact Finset.sum_eq_zero fun k hk ↦ by
    rw [show f k = 0 from Subtype.ext <| funext fun x ↦
      (Fintype.linearIndependent_iff.mp (b.linearIndependent.comp
        (Subtype.val : s → _) Subtype.val_injective)) (fun j : s ↦ (f j.1 : X → ℂ) x) (by
          simpa [Finset.univ_eq_attach, ← Finset.sum_attach s] using hzero x) ⟨k, hk⟩,
      TensorProduct.zero_tmul]

private noncomputable def compHomeomorphLM {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : TauCeti.localSchwartz Y ≃ₗ[ℂ] TauCeti.localSchwartz X where
  toFun f := ⟨(f : Y → ℂ) ∘ e, TauCeti.localSchwartz_comp_homeomorph f.2 e⟩
  invFun g := ⟨(g : X → ℂ) ∘ e.symm, TauCeti.localSchwartz_comp_homeomorph g.2 e.symm⟩
  left_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  right_inv _ := Subtype.ext <| funext fun _ ↦ by simp
  map_add' _ _ := rfl; map_smul' _ _ := rfl

section NonarchPiSchwartz

variable {ι : Type*} [Fintype ι] {K : ι → Type*}
  [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)] [∀ i, TopologicalSpace (K i)]
  [∀ i, IsNonarchimedeanLocalField (K i)]

/-- Pure tensor product `x ↦ ∏ i, f i (x i)` on a finite product of nonarchimedean local fields. -/
@[expose] noncomputable def nonarchPiTensor (f : ∀ i, TauCeti.localSchwartz (K i)) :
    TauCeti.localSchwartz (∀ i, K i) :=
  ⟨fun x : ∀ i, K i ↦ ∏ i, (f i : K i → ℂ) (x i), by
      classical
      induction (Finset.univ : Finset ι) using Finset.induction with
      | empty => simp only [Finset.prod_empty]; exact IsLocallyConstant.const (1 : ℂ)
      | insert a s ha ih =>
          have h : (fun x : ∀ j, K j ↦ ∏ i ∈ insert a s, (f i : K i → ℂ) (x i)) =
              fun x ↦ (f a : K a → ℂ) (x a) * ∏ i ∈ s, (f i : K i → ℂ) (x i) :=
            funext fun _ ↦ Finset.prod_insert ha
          exact h ▸ ((f a).2.1.comp_continuous (continuous_apply a)).mul ih,
    HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i ↦ (f i).2.2)
      fun _ hx i _ ↦ subset_tsupport _ fun h0 ↦ hx (Finset.prod_eq_zero (Finset.mem_univ i) h0)⟩

/-- Pointwise evaluation of `nonarchPiTensor`. -/
@[simp]
theorem nonarchPiTensor_apply (f : ∀ i, TauCeti.localSchwartz (K i)) (x : ∀ i, K i) :
    (nonarchPiTensor f : (∀ i, K i) → ℂ) x = ∏ i, (f i : K i → ℂ) (x i) := rfl

/-- The `ℂ`-linear span of `nonarchPiTensor f` is all of `TauCeti.localSchwartz (∀ i, K i)`. -/
theorem span_range_nonarchPiTensor_eq_top :
    Submodule.span ℂ (Set.range (nonarchPiTensor (K := K))) = ⊤ := by
  classical
  rw [eq_top_iff]; intro Φ _; set S : Set (∀ i, K i) := tsupport (Φ : (∀ i, K i) → ℂ)
  have hloc (x : ∀ i, K i) : ∃ n : ι → ℤ, ∀ u : ∀ i, K i,
      (∀ i, u i ∈ TauCeti.valuationBall (K i) (n i)) →
        (Φ : (∀ i, K i) → ℂ) (x + u) = (Φ : (∀ i, K i) → ℂ) x := by
    have hnbhd : (fun u ↦ x + u) ⁻¹' ((Φ : (∀ i, K i) → ℂ) ⁻¹' {(Φ : (∀ i, K i) → ℂ) x}) ∈
        𝓝 (0 : ∀ i, K i) := (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using (IsLocallyConstant.iff_isOpen_fiber_apply.mp Φ.2.1 x).mem_nhds rfl)
    rw [nhds_pi, Filter.mem_pi'] at hnbhd; rcases hnbhd with ⟨_, t, ht, hsub⟩
    have hball (i : ι) : ∃ n : ℤ, TauCeti.valuationBall (K i) n ⊆ t i := by
      obtain ⟨n, hn⟩ := TauCeti.exists_localLatticeBox_subset_of_mem_nhds_zero (F := K i) (d := 1)
        ((Homeomorph.funUnique (Fin 1) (K i)).continuous.continuousAt.preimage_mem_nhds
          (by simpa using ht i))
      exact ⟨n, fun z hz ↦ hn (TauCeti.mem_localLatticeBox_iff.mpr fun _ ↦ hz)⟩
    choose n hn using hball; exact ⟨n, fun u hu ↦ hsub fun i _ ↦ hn i (hu i)⟩
  choose n_x hn_x using hloc
  let B (m : ι → ℤ) : AddSubgroup (∀ i, K i) :=
    AddSubgroup.pi Set.univ fun i ↦ TauCeti.valuationBallAddSubgroup (K i) (m i)
  have hB_open (m : ι → ℤ) : IsOpen (B m : Set (∀ i, K i)) :=
    isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_valuationBall (m i)
  obtain ⟨_, _, htfin, htsub⟩ := Φ.2.2.elim_finite_subcover_image
    (fun x _ ↦ (hB_open (n_x x)).vadd x) fun x hx ↦
      Set.mem_biUnion hx ⟨0, (B (n_x x)).zero_mem, by simp⟩
  let t : Finset (∀ i, K i) := htfin.toFinset
  have htsub' : S ⊆ ⋃ x ∈ t, x +ᵥ (B (n_x x) : Set (∀ i, K i)) := by
    simpa [t, htfin.mem_toFinset] using htsub
  rcases t.eq_empty_or_nonempty with ht0 | ht_ne
  · rw [show Φ = 0 from Subtype.ext <| funext fun x ↦
      image_eq_zero_of_notMem_tsupport fun hxS ↦ by simpa [ht0] using htsub' hxS]; exact zero_mem _
  · let N i := t.sup' ht_ne fun x ↦ n_x x i; let L : AddSubgroup (∀ i, K i) := B N
    have hL_le x (hx : x ∈ t) : L ≤ B (n_x x) := fun u hu i _ ↦
      valuationBall_antitone (Finset.le_sup' (fun y ↦ n_x y i) hx) (hu i trivial)
    have hconst (a z : ∀ i, K i) (hz : z ∈ a +ᵥ (L : Set (∀ i, K i))) :
        (Φ : (∀ i, K i) → ℂ) z = (Φ : (∀ i, K i) → ℂ) a := by
      by_cases hhit : ∃ y ∈ S, y ∈ a +ᵥ (L : Set (∀ i, K i))
      · rcases hhit with ⟨y, hyS, ⟨uy, huy, rfl⟩⟩; rcases hz with ⟨uz, huz, rfl⟩
        rcases Set.mem_iUnion₂.mp (htsub' hyS) with ⟨x, hxt, ⟨ux, hux, hyx⟩⟩
        have hstep w (hw : w ∈ L) : (Φ : (∀ i, K i) → ℂ) (a + w) = (Φ : (∀ i, K i) → ℂ) x := by
          have h1 : (a + w) - x = ux + (w - uy) := by
            rw [show a + w - x = (a + uy) - x + (w - uy) by abel, ← (show x + ux = a + uy from hyx)]
            abel
          have hdiff : (a + w) - x ∈ B (n_x x) :=
            h1 ▸ (B (n_x x)).add_mem hux (hL_le x hxt (L.sub_mem hw huy))
          simpa [add_sub_cancel] using hn_x x ((a + w) - x) (fun i ↦ hdiff i trivial)
        simpa [vadd_eq_add] using (hstep uz huz).trans (hstep 0 L.zero_mem).symm
      · rw [image_eq_zero_of_notMem_tsupport fun hz' ↦ hhit ⟨z, hz', hz⟩,
          image_eq_zero_of_notMem_tsupport fun ha ↦ hhit ⟨a, ha, 0, L.zero_mem, by simp⟩]
    let q : (∀ i, K i) → (∀ i, K i) ⧸ L := QuotientAddGroup.mk
    have : DiscreteTopology ((∀ i, K i) ⧸ L) := discreteTopology_iff_isOpen_singleton_zero.mpr <|
      (Set.ext fun c ↦ ⟨fun ⟨x, hx, hc⟩ ↦ hc ▸ (QuotientAddGroup.eq_zero_iff x).mpr hx,
        fun hc ↦ hc ▸ ⟨0, L.zero_mem, rfl⟩⟩ : q '' (L : Set (∀ i, K i)) = {0}) ▸
      QuotientAddGroup.isOpenMap_coe _ (hB_open N)
    have hfin_q : (q '' S).Finite := (Φ.2.2.image continuous_quotient_mk').finite_of_discrete
    choose rep hrep using (Quotient.exists_rep : ∀ c : (∀ i, K i) ⧸ L, ∃ a, q a = c)
    let reps : Finset (∀ i, K i) := hfin_q.toFinset.image rep
    have hdisj a (ha : a ∈ reps) b (hb : b ∈ reps) (hab : a ≠ b) :
        Disjoint (a +ᵥ (L : Set (∀ i, K i))) (b +ᵥ (L : Set (∀ i, K i))) := by
      rw [Set.disjoint_left]; rintro _ ⟨ua, hua, hza⟩ ⟨ub, hub, hzb⟩
      rcases Finset.mem_image.mp ha with ⟨ca, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨cb, _, rfl⟩
      have hdiff : -rep ca + rep cb = ua - ub := by
        rw [show -rep ca + rep cb = (rep cb + ub) - rep ca - ub by abel,
          (show rep cb + ub = rep ca + ua from hzb.trans hza.symm)]; abel
      exact hab (congrArg rep ((hrep ca).symm.trans
        ((QuotientAddGroup.eq.mpr (hdiff ▸ L.sub_mem hua hub)).trans (hrep cb))))
    let indFactor (a : ∀ i, K i) (i : ι) : TauCeti.localSchwartz (K i) :=
      ⟨(a i +ᵥ TauCeti.valuationBall (K i) (N i)).indicator (fun _ ↦ 1),
        TauCeti.localSchwartz_indicator_isCompact_isOpen
          ((isCompact_valuationBall (N i)).image (continuous_const.add continuous_id))
          ((isOpen_valuationBall (N i)).vadd (a i)) 1⟩
    have hind_eq (a z : ∀ i, K i) : (nonarchPiTensor (indFactor a) : (∀ i, K i) → ℂ) z =
        (a +ᵥ (L : Set (∀ i, K i))).indicator (fun _ ↦ (1 : ℂ)) z := by
      have hiff : z ∈ a +ᵥ (L : Set (∀ i, K i)) ↔
          ∀ i, z i ∈ a i +ᵥ TauCeti.valuationBall (K i) (N i) :=
        ⟨fun ⟨u, hu, h⟩ i ↦ ⟨u i, hu i trivial, congrFun h i⟩, fun hz ↦ by
          choose u hu hzu using hz; exact ⟨u, fun i _ ↦ hu i, funext hzu⟩⟩
      rw [nonarchPiTensor_apply]; by_cases hz : z ∈ a +ᵥ (L : Set (∀ i, K i))
      · rw [Set.indicator_of_mem hz]
        exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hiff.mp hz i) (fun _ ↦ (1 : ℂ))
      · rw [Set.indicator_of_notMem hz]; obtain ⟨i, hi⟩ := not_forall.mp (mt hiff.mpr hz)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi (fun _ ↦ (1 : ℂ)))
    have hΦ_eq : Φ = ∑ a ∈ reps, ((Φ : (∀ i, K i) → ℂ) a) • nonarchPiTensor (indFactor a) := by
      apply Subtype.ext; ext z
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hind_eq]
      by_cases hz : ∃ a ∈ reps, z ∈ a +ᵥ (L : Set (∀ i, K i))
      · rcases hz with ⟨a, ha, hza⟩
        rw [Finset.sum_eq_single a (fun b hb hba ↦ by
          rw [Set.indicator_of_notMem fun hzb ↦
            (Set.disjoint_left.mp (hdisj a ha b hb hba.symm)) hza hzb, mul_zero])
          (fun ha' ↦ (ha' ha).elim), Set.indicator_of_mem hza, mul_one, hconst a z hza]
      · rw [image_eq_zero_of_notMem_tsupport (f := (Φ : (∀ i, K i) → ℂ)) fun hzS ↦
          hz ⟨rep (q z), Finset.mem_image_of_mem rep (hfin_q.mem_toFinset.mpr ⟨z, hzS, rfl⟩),
            -rep (q z) + z, QuotientAddGroup.eq.mp (hrep (q z)),
            by dsimp only; rw [vadd_eq_add, add_neg_cancel_left]⟩]
        exact (Finset.sum_eq_zero fun a ha ↦ by
          rw [Set.indicator_of_notMem fun hza ↦ hz ⟨a, ha, hza⟩, mul_zero]).symm
    exact hΦ_eq ▸ Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨indFactor a, rfl⟩)

/-- Two `ℂ`-linear functionals on `TauCeti.localSchwartz (∀ i, K i)` agree if they agree on pure
tensors `nonarchPiTensor f`. -/
theorem linearMap_ext_nonarchPiTensor {T₁ T₂ : TauCeti.localSchwartz (∀ i, K i) →ₗ[ℂ] ℂ}
    (h : ∀ f, T₁ (nonarchPiTensor f) = T₂ (nonarchPiTensor f)) : T₁ = T₂ :=
  LinearMap.ext_on_range (span_range_nonarchPiTensor_eq_top (K := K)) h

private noncomputable def finProdLocalSchwartzEquiv {n : ℕ} (K : Fin (n + 1) → Type*)
    [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)] [∀ i, TopologicalSpace (K i)]
    [∀ i, IsNonarchimedeanLocalField (K i)] :
    TauCeti.localSchwartz (K 0) ⊗[ℂ] TauCeti.localSchwartz (∀ i : Fin n, K i.succ) ≃ₗ[ℂ]
      TauCeti.localSchwartz (K 0 × (∀ i : Fin n, K i.succ)) :=
  LinearEquiv.ofBijective (prodLocalSchwartzLM _ _) ⟨prodLocalSchwartzLM_injective _ _, fun Φ ↦ by
    let e := piFinSuccHomeomorph K
    have hsub : Submodule.span ℂ (Set.range (nonarchPiTensor (K := K))) ≤
        Submodule.map (compHomeomorphLM e).toLinearMap
          (LinearMap.range (prodLocalSchwartzLM _ _)) :=
      Submodule.span_le.mpr fun _ ⟨f, hf⟩ ↦ hf ▸ ⟨(compHomeomorphLM e).symm (nonarchPiTensor f),
        ⟨f 0 ⊗ₜ[ℂ] nonarchPiTensor (fun i ↦ f i.succ), Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
          simp [prodLocalSchwartzLM, compHomeomorphLM, e, piFinSuccHomeomorph,
            Fin.prod_univ_succ]⟩, LinearEquiv.apply_symm_apply _ _⟩
    rcases hsub (span_range_nonarchPiTensor_eq_top (K := K) ▸ Submodule.mem_top) with
      ⟨_, ⟨u, hu⟩, hΦ'⟩
    exact ⟨u, hu.trans ((compHomeomorphLM e).injective hΦ')⟩⟩

private noncomputable def finNonarchPiTensorFunctional :
    ∀ {n : ℕ} {K : Fin n → Type*} [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
      [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)],
      (∀ i, TauCeti.localSchwartz (K i) →ₗ[ℂ] ℂ) → (TauCeti.localSchwartz (∀ i, K i) →ₗ[ℂ] ℂ)
  | 0, K, _, _, _, _, _ => ⟨⟨fun Φ ↦ (Φ : (∀ i : Fin 0, K i) → ℂ) 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  | _ + 1, K, _, _, _, _, T =>
      (TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (T 0)
        (finNonarchPiTensorFunctional fun i ↦ T i.succ))).comp
          ((finProdLocalSchwartzEquiv K).symm.toLinearMap.comp
            (compHomeomorphLM (piFinSuccHomeomorph K)).symm.toLinearMap)

private theorem finNonarchPiTensorFunctional_nonarchPiTensor :
    ∀ {n : ℕ} {K : Fin n → Type*} [∀ i, Field (K i)] [∀ i, ValuativeRel (K i)]
      [∀ i, TopologicalSpace (K i)] [∀ i, IsNonarchimedeanLocalField (K i)]
      (T : ∀ i, TauCeti.localSchwartz (K i) →ₗ[ℂ] ℂ) (f : ∀ i, TauCeti.localSchwartz (K i)),
      finNonarchPiTensorFunctional T (nonarchPiTensor f) = ∏ i, T i (f i)
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, K, _, _, _, _, T, f => by
      have hsplit : (compHomeomorphLM (piFinSuccHomeomorph K)).symm (nonarchPiTensor f) =
          finProdLocalSchwartzEquiv K (f 0 ⊗ₜ[ℂ] nonarchPiTensor (fun i ↦ f i.succ)) :=
        Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
          simp [finProdLocalSchwartzEquiv, prodLocalSchwartzLM, compHomeomorphLM,
            piFinSuccHomeomorph, Fin.prod_univ_succ]
      simp only [finNonarchPiTensorFunctional, LinearMap.comp_apply, LinearEquiv.coe_coe, hsplit,
        LinearEquiv.symm_apply_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply']
      rw [finNonarchPiTensorFunctional_nonarchPiTensor, Fin.prod_univ_succ]

/-- Existence of the algebraic tensor-product functional on `TauCeti.localSchwartz (∀ i, K i)`. -/
noncomputable def nonarchPiTensorFunctional (T : ∀ i, TauCeti.localSchwartz (K i) →ₗ[ℂ] ℂ) :
    TauCeti.localSchwartz (∀ i, K i) →ₗ[ℂ] ℂ :=
  let e := Fintype.equivFin ι
  (finNonarchPiTensorFunctional fun j ↦ T (e.symm j)).comp
    (compHomeomorphLM (Homeomorph.piCongrLeft (Y := K) e.symm).symm).symm.toLinearMap

/-- Evaluation of `nonarchPiTensorFunctional T` on pure tensors `nonarchPiTensor f`. -/
@[simp]
theorem nonarchPiTensorFunctional_nonarchPiTensor
    (T : ∀ i, TauCeti.localSchwartz (K i) →ₗ[ℂ] ℂ) (f : ∀ i, TauCeti.localSchwartz (K i)) :
    nonarchPiTensorFunctional T (nonarchPiTensor f) = ∏ i, T i (f i) := by
  let e := Fintype.equivFin ι
  let h := compHomeomorphLM (Homeomorph.piCongrLeft (Y := K) e.symm).symm
  have hcomp : h.symm (nonarchPiTensor f) = nonarchPiTensor fun j ↦ f (e.symm j) :=
    h.injective <| (LinearEquiv.apply_symm_apply _ _).trans <| Subtype.ext <| funext fun _ ↦
      (Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl).symm
  change finNonarchPiTensorFunctional (fun j ↦ T (e.symm j)) (h.symm (nonarchPiTensor f)) = _
  rw [hcomp, finNonarchPiTensorFunctional_nonarchPiTensor]
  exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

/-- Uniqueness of the algebraic tensor-product functional on `TauCeti.localSchwartz (∀ i, K i)`. -/
theorem eq_nonarchPiTensorFunctional_of_nonarchPiTensor
    {Z : TauCeti.localSchwartz (∀ i, K i) →ₗ[ℂ] ℂ}
    {T : ∀ i, TauCeti.localSchwartz (K i) →ₗ[ℂ] ℂ}
    (h : ∀ f, Z (nonarchPiTensor f) = ∏ i, T i (f i)) : Z = nonarchPiTensorFunctional T :=
  linearMap_ext_nonarchPiTensor fun f ↦
    (h f).trans (nonarchPiTensorFunctional_nonarchPiTensor T f).symm

end NonarchPiSchwartz

/-! ### Part 3: Combined $S$-Local Schwartz Space & Tensor Factorization of $Z_S$ -/

section SLocalFactorization
variable (F : Type*) [Field F] [NumberField F] (S_f : Finset (HeightOneSpectrum (𝓞 F)))
private local instance (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

/-- The $S$-local Schwartz space
$\mathcal{S}(\mathbb{A}_{F,S}) \simeq \mathcal{S}(\mathbb{A}_{F,S_\infty}) \otimes_{\mathbb{C}}
C_c^\infty(\prod_{v \in S_f} F_v)$. -/
abbrev SLocalSchwartz : Type _ :=
  𝓢(mixedSpace F, ℂ) ⊗[ℂ] TauCeti.localSchwartz (∀ v : S_f, v.1.adicCompletion F)

variable {F S_f}

/-- The $S$-local tensor-product linear functional `Z_inf ⊗ (⊗_{v ∈ S_f} Z_fin v)`. -/
noncomputable def sLocalTensorFunctional (Z_inf : 𝓢(mixedSpace F, ℂ) →ₗ[ℂ] ℂ)
    (Z_fin : ∀ v : S_f, TauCeti.localSchwartz (v.1.adicCompletion F) →ₗ[ℂ] ℂ) :
    SLocalSchwartz F S_f →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ Z_inf (nonarchPiTensorFunctional Z_fin))

/-- Evaluation of `sLocalTensorFunctional` on an elementary tensor `f_inf ⊗ₜ f_fin`. -/
@[simp] theorem sLocalTensorFunctional_tmul (Z_inf : 𝓢(mixedSpace F, ℂ) →ₗ[ℂ] ℂ)
    (Z_fin : ∀ v : S_f, TauCeti.localSchwartz (v.1.adicCompletion F) →ₗ[ℂ] ℂ)
    (f_inf : 𝓢(mixedSpace F, ℂ)) (f_fin : TauCeti.localSchwartz (∀ v : S_f, v.1.adicCompletion F)) :
    sLocalTensorFunctional Z_inf Z_fin (f_inf ⊗ₜ[ℂ] f_fin) =
      Z_inf f_inf * nonarchPiTensorFunctional Z_fin f_fin := by simp [sLocalTensorFunctional]

/-- Evaluation of `sLocalTensorFunctional` on `f_inf ⊗ₜ nonarchPiTensor f_fin`. -/
theorem sLocalTensorFunctional_tmul_nonarchPiTensor (Z_inf : 𝓢(mixedSpace F, ℂ) →ₗ[ℂ] ℂ)
    (Z_fin : ∀ v : S_f, TauCeti.localSchwartz (v.1.adicCompletion F) →ₗ[ℂ] ℂ)
    (f_inf : 𝓢(mixedSpace F, ℂ)) (f_fin : ∀ v : S_f, TauCeti.localSchwartz (v.1.adicCompletion F)) :
    sLocalTensorFunctional Z_inf Z_fin (f_inf ⊗ₜ[ℂ] nonarchPiTensor f_fin) =
      Z_inf f_inf * ∏ v : S_f, Z_fin v (f_fin v) := by
  rw [sLocalTensorFunctional_tmul, nonarchPiTensorFunctional_nonarchPiTensor]

/-- **Main $S$-local tensor factorization theorem**: uniqueness on elementary pure tensors. -/
theorem eq_sLocalTensorFunctional_of_pureTensor {Z_S : SLocalSchwartz F S_f →ₗ[ℂ] ℂ}
    {Z_inf : 𝓢(mixedSpace F, ℂ) →ₗ[ℂ] ℂ}
    {Z_fin : ∀ v : S_f, TauCeti.localSchwartz (v.1.adicCompletion F) →ₗ[ℂ] ℂ}
    (h : ∀ f_inf f_fin, Z_S (f_inf ⊗ₜ[ℂ] nonarchPiTensor f_fin) =
      Z_inf f_inf * ∏ v : S_f, Z_fin v (f_fin v)) : Z_S = sLocalTensorFunctional Z_inf Z_fin :=
  TensorProduct.ext' fun f_inf g ↦ LinearMap.congr_fun
    (linearMap_ext_nonarchPiTensor
      (T₁ := Z_S.comp (TensorProduct.mk ℂ _ _ f_inf))
      (T₂ := (sLocalTensorFunctional Z_inf Z_fin).comp (TensorProduct.mk ℂ _ _ f_inf))
      fun f_fin ↦ (h f_inf f_fin).trans (sLocalTensorFunctional_tmul_nonarchPiTensor ..).symm) g

/-- **Full $S$-local completed tensor factorization theorem**: Archimedean + finite places. -/
theorem eq_sLocalCompletedTensorFunctional_of_pureTensor {Z_S : SLocalSchwartz F S_f →ₗ[ℂ] ℂ}
    {Z_inf : 𝓢(mixedSpace F, ℂ) →L[ℂ] ℂ}
    {Z_real : {w : InfinitePlace F // w.IsReal} → 𝓢(ℝ, ℂ) →L[ℂ] ℂ}
    {Z_cplx : {w : InfinitePlace F // w.IsComplex} → 𝓢(ℂ, ℂ) →L[ℂ] ℂ}
    {Z_fin : ∀ v : S_f, TauCeti.localSchwartz (v.1.adicCompletion F) →ₗ[ℂ] ℂ}
    (hS : ∀ f_inf f_fin, Z_S (f_inf ⊗ₜ[ℂ] nonarchPiTensor f_fin) =
      Z_inf f_inf * ∏ v : S_f, Z_fin v (f_fin v))
    (hinf : ∀ fReal fCplx, Z_inf (mixedPureTensor fReal fCplx) =
      (∏ᶠ w, Z_real w (fReal w)) * (∏ᶠ w, Z_cplx w (fCplx w))) :
    Z_S = sLocalTensorFunctional
      (mixedCompletedTensorFunctional Z_real Z_cplx).toLinearMap Z_fin :=
  eq_mixedCompletedTensorFunctional_of_pureTensor hinf ▸ eq_sLocalTensorFunctional_of_pureTensor hS
end SLocalFactorization

/-! ### Local Non-Archimedean Tate Zeta Functional & Concrete Instantiation on $\mathbb{Q}$ -/

section LocalTateZeta
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The unramified test function $\mathbf{1}_{\mathcal{O}_K} \in C_c^\infty(K)$. -/
@[expose] noncomputable def nonarchIntegerIndicator : TauCeti.localSchwartz K :=
  ⟨(𝒪[K] : Set K).indicator (fun _ ↦ 1), TauCeti.localSchwartz_indicator_isCompact_isOpen
    (IsNonarchimedeanLocalField.isCompact_closedBall K 1) Valuation.isOpen_integer 1⟩

/-- Pointwise evaluation of `nonarchIntegerIndicator`. -/
@[simp] theorem nonarchIntegerIndicator_apply (x : K) :
    (nonarchIntegerIndicator K : K → ℂ) x = (𝒪[K] : Set K).indicator (fun _ ↦ 1) x := rfl

private lemma isOpen_integralUnitsLocus : IsOpen (TauCeti.integralUnitsLocus K) :=
  (Set.ext fun _ ↦ TauCeti.mem_integralUnitsLocus_iff_coe_mem_integer :
    TauCeti.integralUnitsLocus K = Units.val ⁻¹' (𝒪[K] : Set K)) ▸
  Valuation.isOpen_integer.preimage Units.continuous_val

/-- Every $f \in C_c^\infty(K)$ makes $u \mapsto f(u)\,|u|_K^s$ integrable on $K^\times$ wrt
`TauCeti.localMulHaar K` whenever $\mathrm{Re}(s) > 0$. -/
theorem integrable_localSchwartz_mul_cpow_normalizedAbsoluteValue
    [MeasurableSpace Kˣ] [BorelSpace Kˣ] {s : ℂ} (hs : 0 < s.re) (f : TauCeti.localSchwartz K) :
    Integrable (fun u : Kˣ ↦
      (f : K → ℂ) (u : K) * ((TauCeti.normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s)
      (TauCeti.localMulHaar K) := by
  obtain ⟨C, hC⟩ := f.2.2.exists_bound_of_continuousOn f.2.1.continuous.continuousOn
  have hbound (x : K) : ‖(f : K → ℂ) x‖ ≤ max C 0 := by
    by_cases hx : x ∈ tsupport (f : K → ℂ)
    · exact (hC x hx).trans (le_max_left C 0)
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right C 0
  obtain ⟨t, ht⟩ := f.2.2.elim_finite_subcover (TauCeti.valuationBall K)
    isOpen_valuationBall fun x _ ↦ by
      obtain ⟨n, hn⟩ := TauCeti.exists_mem_localLatticeBox (F := K) (d := 1) (fun _ ↦ x)
      exact Set.mem_iUnion.mpr ⟨n, TauCeti.mem_localLatticeBox_iff.mp hn 0⟩
  let m : ℤ := t.fold min 0 id
  have hsupp_sub : tsupport (f : K → ℂ) ⊆ TauCeti.valuationBall K m := fun _ hx ↦
    let ⟨n, hnt, hxn⟩ := Set.mem_iUnion₂.mp (ht hx)
    valuationBall_antitone
      ((Finset.fold_min_le (s := t) (b := (0 : ℤ)) (f := id) (c := n)).mpr
        (Or.inr ⟨n, hnt, le_rfl⟩)) hxn
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  set U : Set Kˣ := (ϖ ^ m) • TauCeti.integralUnitsLocus K
  have hU_eq : U = Units.val ⁻¹' TauCeti.valuationBall K m := by
    ext u; simp only [U, mem_smul_set, mem_preimage, TauCeti.mem_integralUnitsLocus_iff,
      TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, TauCeti.normalizedAbsoluteValue_coe]
    rw [zpow_le_zpow_iff_right₀ (Nat.one_lt_cast.mpr Finite.one_lt_card : (1 : ℚ≥0) < _),
      neg_le_neg_iff]
    refine ⟨fun ⟨v, hv, h⟩ ↦ ?_, fun hu ↦ ⟨(ϖ ^ m)⁻¹ * u, ?_, by simp [smul_eq_mul]⟩⟩
    · rw [← h, smul_eq_mul, map_mul, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
        toAdd_mul, toAdd_ofAdd]; omega
    · rw [map_mul, map_inv, TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ,
        toAdd_mul, toAdd_inv, toAdd_ofAdd]; omega
  let g : Kˣ → ℂ := fun u ↦ ((TauCeti.normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s
  have hcont_g : Continuous g :=
    (funext fun u ↦ by simp [g] : g = (fun k : Multiplicative ℤ ↦
        ((((Nat.card 𝓀[K] : ℚ≥0) ^ (-k.toAdd) : ℚ≥0) : ℝ) : ℂ) ^ s) ∘
        TauCeti.normalizedValuation K) ▸
      continuous_of_discreteTopology.comp (TauCeti.continuous_normalizedValuation K)
  have hmul_g (u : Kˣ) : g ((ϖ ^ m) * u) = g (ϖ ^ m) * g u := by
    simp only [g, Units.val_mul, map_mul, NNRat.cast_mul, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (NNRat.cast_nonneg _) (NNRat.cast_nonneg _)]
  have hint_ind : Integrable (U.indicator g) (TauCeti.localMulHaar K) := by
    have hint0 : Integrable ((TauCeti.integralUnitsLocus K).indicator g) (TauCeti.localMulHaar K) :=
      (integrable_indicator_iff (isOpen_integralUnitsLocus K).measurableSet).mpr
        ((TauCeti.integrableOn_cpow_normalizedAbsoluteValue_iff s).mpr hs)
    have hcomp : Integrable (U.indicator g ∘ fun u : Kˣ ↦ (ϖ ^ m) * u) (TauCeti.localMulHaar K) :=
      (hint0.const_mul (g (ϖ ^ m))).congr (.of_forall fun u ↦ by
        by_cases hu : u ∈ TauCeti.integralUnitsLocus K
        · have hu' : (ϖ ^ m) * u ∈ U := ⟨u, hu, rfl⟩; simp [hu, hu', hmul_g]
        · have hu' : (ϖ ^ m) * u ∉ U := fun ⟨_, hv, h⟩ ↦ hu (mul_left_cancel h ▸ hv)
          simp [hu, hu'])
    rw [← MeasureTheory.map_mul_left_eq_self (TauCeti.localMulHaar K) (ϖ ^ m)]
    exact (Homeomorph.mulLeft (ϖ ^ m)).measurableEmbedding.integrable_map_iff.mpr hcomp
  refine (hint_ind.norm.const_mul (max C 0)).mono'
    ((f.2.1.continuous.comp Units.continuous_val).mul hcont_g).aestronglyMeasurable
    (.of_forall fun u ↦ ?_)
  rw [norm_mul]; by_cases hu : u ∈ U
  · rw [Set.indicator_of_mem hu]; exact mul_le_mul_of_nonneg_right (hbound (u : K)) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hu (hU_eq ▸ hsupp_sub hmem)), norm_zero,
      zero_mul]; exact mul_nonneg (le_max_right C 0) (norm_nonneg _)

/-- **Non-Archimedean local Tate zeta linear functional** on $C_c^\infty(K)$ for
$\mathrm{Re}(s) > 0$: $Z_K(f, s) = \int_{K^\times} f(u)\,|u|_K^s\,d\mu_K^\times(u)$. -/
@[expose] noncomputable def nonarchTateZetaLinearMap [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (s : ℂ) (hs : 0 < s.re) : TauCeti.localSchwartz K →ₗ[ℂ] ℂ where
  toFun f := ∫ u : Kˣ, (f : K → ℂ) (u : K) *
    ((TauCeti.normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s ∂(TauCeti.localMulHaar K)
  map_add' f g := by
    change ∫ u : Kˣ, ((f : K → ℂ) (u : K) + (g : K → ℂ) (u : K)) * _ ∂_ = _; simp_rw [add_mul]
    exact integral_add (integrable_localSchwartz_mul_cpow_normalizedAbsoluteValue K hs f)
      (integrable_localSchwartz_mul_cpow_normalizedAbsoluteValue K hs g)
  map_smul' c f := by
    change ∫ u : Kˣ, (c * (f : K → ℂ) (u : K)) * _ ∂_ = _
    simp_rw [mul_assoc]; exact integral_const_mul c _

/-- Evaluation formula for `nonarchTateZetaLinearMap`. -/
theorem nonarchTateZetaLinearMap_apply [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    (s : ℂ) (hs : 0 < s.re) (f : TauCeti.localSchwartz K) :
    nonarchTateZetaLinearMap K s hs f =
      ∫ u : Kˣ, (f : K → ℂ) (u : K) *
        ((TauCeti.normalizedAbsoluteValue K u : ℝ) : ℂ) ^ s ∂(TauCeti.localMulHaar K) := rfl

/-- Evaluating `nonarchTateZetaLinearMap K s hs` on $\mathbf{1}_{\mathcal{O}_K}$ yields
$\zeta_K(s) = (1 - q_K^{-s})^{-1}$. -/
@[simp] theorem nonarchTateZetaLinearMap_integerIndicator [MeasurableSpace Kˣ] [BorelSpace Kˣ]
    {s : ℂ} (hs : 0 < s.re) :
    nonarchTateZetaLinearMap K s hs (nonarchIntegerIndicator K) = TauCeti.localEulerFactor K s := by
  rw [nonarchTateZetaLinearMap_apply, ← TauCeti.setIntegral_cpow_normalizedAbsoluteValue hs,
    ← integral_indicator (isOpen_integralUnitsLocus K).measurableSet]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only; rw [nonarchIntegerIndicator_apply]
  by_cases hu : u ∈ TauCeti.integralUnitsLocus K
  · rw [Set.indicator_of_mem (TauCeti.mem_integralUnitsLocus_iff_coe_mem_integer.mp hu),
      Set.indicator_of_mem hu, one_mul]
  · rw [Set.indicator_of_notMem (mt TauCeti.mem_integralUnitsLocus_iff_coe_mem_integer.mpr hu),
      Set.indicator_of_notMem hu, zero_mul]
end LocalTateZeta

section ConcreteRatWitness
private instance (v : HeightOneSpectrum (𝓞 ℚ)) : Finite (𝓞 ℚ ⧸ v.asIdeal) :=
  Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot

private noncomputable instance (v : HeightOneSpectrum (𝓞 ℚ)) :
    MeasurableSpace (v.adicCompletion ℚ)ˣ := borel _

private instance (v : HeightOneSpectrum (𝓞 ℚ)) : BorelSpace (v.adicCompletion ℚ)ˣ := ⟨rfl⟩

/-- The height-one prime ideal $(2)$ of $\mathcal{O}_{\mathbb{Q}} \simeq \mathbb{Z}$. -/
noncomputable def ratPrimeTwo : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) (Ideal.span {(2 : ℤ)})
  isPrime := ((Ideal.span_singleton_prime (by decide : (2 : ℤ) ≠ 0)).mpr Int.prime_two).comap _
  ne_bot hbot := by
    have h2 : (2 : 𝓞 ℚ) ∈ Ideal.comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
        (Ideal.span {(2 : ℤ)}) := by
      change Rat.ringOfIntegersEquiv (2 : 𝓞 ℚ) ∈ Ideal.span {(2 : ℤ)}
      rw [map_ofNat]; exact Ideal.subset_span rfl
    rw [hbot, Ideal.mem_bot] at h2; exact (by norm_num : (2 : 𝓞 ℚ) ≠ 0) h2

/-- The residue field of $\mathbb{Q}_2$ at `ratPrimeTwo` has cardinality $2$. -/
theorem natCard_residueField_ratPrimeTwo :
    Nat.card 𝓀[ratPrimeTwo.adicCompletion ℚ] = 2 := by
  let e1 := Ideal.quotientEquiv ratPrimeTwo.asIdeal (Ideal.span {(2 : ℤ)}) Rat.ringOfIntegersEquiv
    (Ideal.map_comap_of_surjective _ Rat.ringOfIntegersEquiv.surjective _).symm
  rw [← Nat.card_congr (ratPrimeTwo.residueFieldEquivAdicCompletion (K := ℚ)).toEquiv,
    Nat.card_congr (e1.trans (Int.quotientSpanNatEquivZMod 2)).toEquiv, Nat.card_zmod]

private noncomputable def realToEuclidOneCLE : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x
      invFun := fun (y : EuclideanSpace ℝ (Fin 1)) ↦ y 0
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ by ext i; rw [Fin.eq_zero i]
      map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl }

/-- Concrete nonzero Archimedean Gaussian-Hermite integral functional on `𝓢(ℝ, ℂ)`. -/
noncomputable def ratArchFunctional : 𝓢(ℝ, ℂ) →L[ℂ] ℂ :=
  (SchwartzMap.hermiteCoeffCLM 1 0).comp (compCLE realToEuclidOneCLE.symm).toContinuousLinearMap

/-- Ground-state Hermite test function on `ℝ` with `ratArchFunctional ratArchTestFn = 1`. -/
noncomputable def ratArchTestFn : 𝓢(ℝ, ℂ) :=
  compCLE realToEuclidOneCLE (SchwartzMap.hermitePiSchwartz 1 0)

/-- Concrete $S$-local Tate-zeta test functional on `ℚ` for `S_f = {2}` and `Re(s) > 0`. -/
noncomputable def ratPrimeTwoSLocalFunctional (s : ℂ) (hs : 0 < s.re) :
    SLocalSchwartz ℚ {ratPrimeTwo} →ₗ[ℂ] ℂ :=
  sLocalTensorFunctional (mixedCompletedTensorFunctional (F := ℚ) (fun _ ↦ ratArchFunctional)
    (fun _ ↦ evalZeroCLM ℂ)).toLinearMap
    (fun v ↦ nonarchTateZetaLinearMap (v.1.adicCompletion ℚ) s hs)

/-- Canonical unramified pure test tensor in `SLocalSchwartz ℚ {ratPrimeTwo}`. -/
noncomputable def ratPrimeTwoTestTensor : SLocalSchwartz ℚ {ratPrimeTwo} :=
  mixedPureTensor (F := ℚ) (fun _ ↦ ratArchTestFn) (fun _ ↦ 0) ⊗ₜ[ℂ]
    nonarchPiTensor (fun v : ({ratPrimeTwo} : Finset _) ↦
      nonarchIntegerIndicator (v.1.adicCompletion ℚ))

/-- **Concrete non-vacuous $S$-local instantiation on $\mathbb{Q}$ at $S_f = \{2\}$**:
evaluates to $(1 - 2^{-s})^{-1} \neq 0$ on `ratPrimeTwoTestTensor` for $\mathrm{Re}(s) > 0$. -/
theorem sLocalTensorFunctional_rat_primeTwo_eval {s : ℂ} (hs : 0 < s.re) :
    ratPrimeTwoSLocalFunctional s hs ratPrimeTwoTestTensor = (1 - (2 : ℂ) ^ (-s))⁻¹ ∧
      (1 - (2 : ℂ) ^ (-s))⁻¹ ≠ 0 := by
  classical
  dsimp only [ratPrimeTwoSLocalFunctional, ratPrimeTwoTestTensor]
  rw [sLocalTensorFunctional_tmul_nonarchPiTensor]
  have hreal : ratArchFunctional ratArchTestFn = 1 := by
    have hid : (compCLE realToEuclidOneCLE.symm) ratArchTestFn =
        SchwartzMap.hermitePiSchwartz 1 0 := by
      ext x; change SchwartzMap.hermitePiSchwartz 1 0
        (realToEuclidOneCLE (realToEuclidOneCLE.symm x)) = _
      rw [realToEuclidOneCLE.apply_symm_apply]
    change SchwartzMap.hermiteCoeffCLM 1 0 ((compCLE realToEuclidOneCLE.symm) ratArchTestFn) = 1
    rw [hid, SchwartzMap.hermiteCoeffCLM_hermitePiSchwartz]; simp
  have : IsEmpty {w : InfinitePlace ℚ // w.IsComplex} := ⟨fun ⟨w, hw⟩ ↦
    (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr hw)
      (NumberField.InfinitePlace.isReal_iff.mpr
        (NumberField.ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim _ _)))⟩
  change (mixedCompletedTensorFunctional _ _ (mixedPureTensor _ _)) * _ = _ ∧ _
  rw [mixedCompletedTensorFunctional_mixedPureTensor, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype, Finset.prod_eq_one (fun _ _ ↦ hreal),
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_mul,
    Finset.univ_unique (α := ({ratPrimeTwo} : Finset _)), Finset.prod_singleton,
    nonarchTateZetaLinearMap_integerIndicator]
  have heul : TauCeti.localEulerFactor (ratPrimeTwo.adicCompletion ℚ) s =
      (1 - (2 : ℂ) ^ (-s))⁻¹ := by
    rw [TauCeti.localEulerFactor_def, natCard_residueField_ratPrimeTwo]; norm_cast
  exact ⟨heul, heul ▸ TauCeti.localEulerFactor_ne_zero (ratPrimeTwo.adicCompletion ℚ) hs⟩

/-- At $s = 1$, the concrete $S$-local instantiation on $\mathbb{Q}$ at $S_f = \{2\}$ equals $2$. -/
theorem sLocalTensorFunctional_rat_primeTwo_eval_one :
    ratPrimeTwoSLocalFunctional 1 (by simp) ratPrimeTwoTestTensor = 2 :=
  (sLocalTensorFunctional_rat_primeTwo_eval (s := 1) (by simp)).1.trans <| by
    rw [Complex.cpow_neg_one]; norm_num
end ConcreteRatWitness

end NumberField.IdelicZeta
