/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ExteriorCalculus.PolynomialForms
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Koszul Differential, Arnold–Falk–Winther Decompositions, Trimmed Spaces, and Traces

Building on `PaperLib.Geometry.ExteriorCalculus.PolynomialForms`, this module develops the
basis-free Koszul contraction differential $\kappa_{x_0}$, Cartan's homotopy formula, the Koszul
polynomial subspaces $\mathcal{K}_r^\ell(V, x_0)$, the Arnold–Falk–Winther direct sum
decompositions and isomorphisms, the trimmed polynomial differential form spaces
$\mathcal{P}_r^-\Lambda^\ell(V, x_0)$, affine pullback (trace) preservation
(`lem:traces.trimmed`), basepoint independence, and concrete non-vacuity witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `ExteriorCalculus.koszulDiff`, `ExteriorCalculus.koszulDiffL`: Koszul contraction `κ_{x₀}`,
  nilpotency `koszulDiff_koszulDiff`, and degree-raising on polynomial forms.
* `ExteriorCalculus.koszulDiff_extDeriv_of_mem_homogPolyFormAt_zero`,
  `ExteriorCalculus.extDeriv_koszulDiff_add_koszulDiff_extDeriv`: Cartan's homotopy formula.
* `ExteriorCalculus.koszulSpace`, `ExteriorCalculus.eq_zero_of_mem_koszulSpace_of_extDeriv_eq_zero`,
  `ExteriorCalculus.polyForm_zero_sup_koszulSpace_zero`,
  `ExteriorCalculus.range_extDerivPolyL_sup_koszulSpace`,
  `ExteriorCalculus.exists_mem_koszulSpace_extDeriv_eq`,
  `ExteriorCalculus.polyFormKoszulEquiv`: Koszul subspaces and Arnold–Falk–Winther decompositions.
* `ExteriorCalculus.trimmedPolyForm`, `ExteriorCalculus.trimmedPolyForm_succ_eq_sup`,
  `ExteriorCalculus.trimmedPolyForm_top_degree`, `ExteriorCalculus.trimmedPolyFormKoszulEquiv`,
  `ExteriorCalculus.extDeriv_mem_trimmedPolyForm`: trimmed polynomial differential form spaces.
* `ExteriorCalculus.affinePullback`, `ExteriorCalculus.extDeriv_affinePullback`,
  `ExteriorCalculus.affinePullback_mem_polyForm`,
  `ExteriorCalculus.affinePullback_mem_trimmedPolyForm`,
  `ExteriorCalculus.trimmedPolyForm_eq_of_basepoint`: affine pullback functoriality, trace
  preservation (`lem:traces.trimmed`), and basepoint independence.
* `ExteriorCalculus.koszulSpace_euclideanFin2_ne_bot`,
  `ExteriorCalculus.polyForm_lt_trimmedPolyForm_euclideanFin2`,
  `ExteriorCalculus.trimmedPolyForm_lt_polyForm_euclideanFin2`: non-vacuity and strict-inclusion
  witnesses on `EuclideanSpace ℝ (Fin 2)`.
-/

@[expose] public section

noncomputable section

namespace ExteriorCalculus

private theorem extDeriv_zero_form_kt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℓ : ℕ} : extDeriv (0 : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) = 0 := by
  ext x v; simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

/-! ### Section 1: Koszul Differential and Cartan Homotopy Formula -/

section KoszulAndCartan

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Koszul contraction differential `κ_{x₀} ω (x) = ι_{x - x₀} (ω x)`. -/
def koszulDiff (x₀ : V) {ℓ : ℕ} (ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) :
    V → V [⋀^Fin ℓ]→L[ℝ] ℝ :=
  fun x ↦ (ω x).curryLeft (x - x₀)

theorem koszulDiff_def (x₀ : V) {ℓ : ℕ} (ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) :
    koszulDiff x₀ ω = fun x ↦ (ω x).curryLeft (x - x₀) := rfl

@[simp]
theorem koszulDiff_apply (x₀ : V) {ℓ : ℕ} (ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) (x : V) :
    koszulDiff x₀ ω x = (ω x).curryLeft (x - x₀) := rfl

@[simp]
theorem koszulDiff_zero (x₀ : V) {ℓ : ℕ} :
    koszulDiff x₀ (0 : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) = 0 := by ext x v; simp [koszulDiff]

@[simp]
theorem koszulDiff_add (x₀ : V) {ℓ : ℕ} (ω₁ ω₂ : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) :
    koszulDiff x₀ (ω₁ + ω₂) = koszulDiff x₀ ω₁ + koszulDiff x₀ ω₂ := by ext x v; simp [koszulDiff]

@[simp]
theorem koszulDiff_smul (x₀ : V) {ℓ : ℕ} (c : ℝ) (ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) :
    koszulDiff x₀ (c • ω) = c • koszulDiff x₀ ω := by ext x v; simp [koszulDiff]

/-- The Koszul differential `κ_{x₀}` bundled as a linear map on differential forms. -/
def koszulDiffL (x₀ : V) (ℓ : ℕ) :
    (V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) →ₗ[ℝ] (V → V [⋀^Fin ℓ]→L[ℝ] ℝ) where
  toFun := koszulDiff x₀
  map_add' := koszulDiff_add x₀
  map_smul' := koszulDiff_smul x₀

@[simp]
theorem koszulDiffL_apply (x₀ : V) (ℓ : ℕ) (ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ) :
    koszulDiffL x₀ ℓ ω = koszulDiff x₀ ω := rfl

/-- The Koszul differential squares to zero: `κ_{x₀} (κ_{x₀} ω) = 0`. -/
@[simp]
theorem koszulDiff_koszulDiff (x₀ : V) {ℓ : ℕ} (ω : V → V [⋀^Fin (ℓ + 2)]→L[ℝ] ℝ) :
    koszulDiff x₀ (koszulDiff x₀ ω) = 0 :=
  funext fun x ↦ (ω x).curryLeft_same (x - x₀)

/-- The Koszul differential raises homogeneous polynomial degree by `1`. -/
theorem koszulDiff_mem_homogPolyFormAt [FiniteDimensional ℝ V] {x₀ : V} {p ℓ : ℕ}
    {ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ} (hω : ω ∈ homogPolyFormAt V x₀ p (ℓ + 1)) :
    koszulDiff x₀ ω ∈ homogPolyFormAt V x₀ (p + 1) ℓ := by
  rw [homogPolyFormAt_def] at hω
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hw ↦ by rw [koszulDiff_add]; exact Submodule.add_mem _ hu hw)
    (fun c _ _ hu ↦ by rw [koszulDiff_smul]; exact Submodule.smul_mem _ c hu) hω
  rintro _ ⟨f, hf, α, rfl⟩
  let b := Module.finBasis ℝ V
  have hexp : koszulDiff x₀ (fun x ↦ f x • α) =
      ∑ i, fun x ↦ (f x * (b.coord i).toContinuousLinearMap (x - x₀)) • (α.curryLeft (b i)) := by
    ext x v
    simp only [koszulDiff_apply, ContinuousAlternatingMap.curryLeft_smul, smul_apply,
      Finset.sum_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr (x - x₀), _root_.map_sum]
    simp [Finset.mul_sum, mul_assoc]
  rw [hexp]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hlin : (fun x ↦ (b.coord i).toContinuousLinearMap (x - x₀)) ∈
      homogPolyScalarAt V x₀ 1 := by
    simpa using prod_mem_homogPolyScalarAt x₀
      (fun _ : Fin 1 ↦ (b.coord i).toContinuousLinearMap)
  exact smul_mem_homogPolyFormAt (mul_mem_homogPolyScalarAt hf hlin) (α.curryLeft (b i))

/-- The Koszul differential maps `polyForm V r (ℓ + 1)` into `polyForm V (r + 1) ℓ`. -/
theorem koszulDiff_mem_polyForm [FiniteDimensional ℝ V] {x₀ : V} {r ℓ : ℕ}
    {ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ} (hω : ω ∈ polyForm V r (ℓ + 1)) :
    koszulDiff x₀ ω ∈ polyForm V (r + 1) ℓ := by
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyForm x₀ hω
  rw [show koszulDiff x₀ (∑ p, c p) = ∑ p, koszulDiff x₀ (c p) from
    _root_.map_sum (koszulDiffL x₀ ℓ) c Finset.univ]
  exact Submodule.sum_mem _ fun p _ ↦
    homogPolyFormAt_le_polyForm x₀ (Nat.succ_le_succ (Nat.lt_succ_iff.mp p.isLt))
      (koszulDiff_mem_homogPolyFormAt (hc p))

private theorem differentiableAt_koszulDiff {x₀ : V} {ℓ : ℕ}
    {ω : V → V [⋀^Fin (ℓ + 1)]→L[ℝ] ℝ} {x : V} (hω : DifferentiableAt ℝ ω x) :
    DifferentiableAt ℝ (koszulDiff x₀ ω) x :=
  ((ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := V) (F := ℝ)
    (n := ℓ)).toContinuousLinearMap.differentiableAt.comp x hω).clm_apply
    (differentiableAt_id.sub (differentiableAt_const x₀))

/-- **Cartan homotopy formula in degree `0`**: `κ_{x₀}(dω) = p • ω` for
`ω ∈ homogPolyFormAt V x₀ p 0`. -/
theorem koszulDiff_extDeriv_of_mem_homogPolyFormAt_zero {x₀ : V} {p : ℕ}
    {ω : V → V [⋀^Fin 0]→L[ℝ] ℝ} (hω : ω ∈ homogPolyFormAt V x₀ p 0) :
    koszulDiff x₀ (extDeriv ω) = (p : ℝ) • ω := by
  rw [homogPolyFormAt_def] at hω
  refine Submodule.span_induction ?_ (by rw [extDeriv_zero_form_kt, koszulDiff_zero, smul_zero])
    ?_ ?_ hω
  · rintro _ ⟨f, hf, α, rfl⟩
    ext x u
    have hdf := (contDiff_of_mem_homogPolyScalarAt hf).differentiable (by simp) x
    rw [koszulDiff_apply, ContinuousAlternatingMap.curryLeft_apply_apply,
      extDeriv_apply (hdf.smul_const α), Fin.sum_univ_one]
    have hrem : (0 : Fin 1).removeNth (Matrix.vecCons (x - x₀) u) = u := Subsingleton.elim _ _
    simp only [Fin.val_zero, pow_zero, one_zsmul, Matrix.cons_val_zero, hrem,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, Pi.smul_apply]
    rw [fderiv_mul_const hdf, smul_apply, smul_eq_mul, mul_comm,
      fderiv_apply_sub_of_mem_homogPolyScalarAt hf x, mul_assoc]
  · intro u w hu hw ihu ihw
    rw [← homogPolyFormAt_def] at hu hw
    rw [show extDeriv (u + w) = extDeriv u + extDeriv w from funext fun x ↦
      extDeriv_add ((contDiff_of_mem_homogPolyFormAt hu).differentiable (by simp) x)
        ((contDiff_of_mem_homogPolyFormAt hw).differentiable (by simp) x),
      koszulDiff_add, ihu, ihw, smul_add]
  · intro c u _ ihu
    rw [show extDeriv (c • u) = c • extDeriv u from funext fun _ ↦ extDeriv_smul c u,
      koszulDiff_smul, ihu, smul_comm]

/-- **Cartan homotopy formula in positive degree**:
`d(κ_{x₀} ω) + κ_{x₀}(dω) = (p + m + 1) • ω` for `ω ∈ homogPolyFormAt V x₀ p (m + 1)`. -/
theorem extDeriv_koszulDiff_add_koszulDiff_extDeriv {x₀ : V} {p m : ℕ}
    {ω : V → V [⋀^Fin (m + 1)]→L[ℝ] ℝ} (hω : ω ∈ homogPolyFormAt V x₀ p (m + 1)) :
    extDeriv (koszulDiff x₀ ω) + koszulDiff x₀ (extDeriv ω) =
      ((p + (m + 1) : ℕ) : ℝ) • ω := by
  rw [homogPolyFormAt_def] at hω
  refine Submodule.span_induction ?_
    (by rw [koszulDiff_zero, extDeriv_zero_form_kt, extDeriv_zero_form_kt, koszulDiff_zero,
      add_zero, smul_zero]) ?_ ?_ hω
  · rintro _ ⟨f, hf, α, rfl⟩
    ext x v
    have hdf := (contDiff_of_mem_homogPolyScalarAt hf).differentiable (by simp) x
    have hdw : DifferentiableAt ℝ (fun y ↦ f y • α) x := hdf.smul_const α
    rw [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      extDeriv_apply (differentiableAt_koszulDiff hdw), koszulDiff_apply,
      ContinuousAlternatingMap.curryLeft_apply_apply, extDeriv_apply hdw]
    conv_lhs => arg 2; rw [Fin.sum_univ_succ]
    have h0 : (-1 : ℤ) ^ (0 : Fin (m + 2)).val •
        fderiv ℝ (fun y ↦ (f y • α) ((0 : Fin (m + 2)).removeNth (Matrix.vecCons (x - x₀) v))) x
          (Matrix.vecCons (x - x₀) v 0) = (p : ℝ) * (f x * α v) := by
      have hrem0 : (0 : Fin (m + 2)).removeNth (Matrix.vecCons (x - x₀) v) = v := by
        ext k; simp [Fin.removeNth]
      simp only [Fin.val_zero, pow_zero, one_zsmul, Matrix.cons_val_zero, hrem0,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [fderiv_mul_const hdf, smul_apply, smul_eq_mul, mul_comm,
        fderiv_apply_sub_of_mem_homogPolyScalarAt hf x, mul_assoc]
    have hsucc : ∀ j : Fin (m + 1),
        (-1 : ℤ) ^ j.succ.val •
          fderiv ℝ (fun y ↦ (f y • α) (j.succ.removeNth (Matrix.vecCons (x - x₀) v))) x
            (Matrix.vecCons (x - x₀) v j.succ) =
          -((-1 : ℤ) ^ j.val •
            (fderiv ℝ f x (v j) * α (Matrix.vecCons (x - x₀) (j.removeNth v)))) := fun j ↦ by
      have hremj : j.succ.removeNth (Matrix.vecCons (x - x₀) v) =
          Matrix.vecCons (x - x₀) (j.removeNth v) := by
        ext k; cases k using Fin.cases with
        | zero => simp [Fin.removeNth]
        | succ k' => simp [Fin.removeNth, Fin.succ_succAbove_succ]
      simp only [Fin.val_succ, pow_succ, Matrix.cons_val_succ, hremj,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      rw [fderiv_mul_const hdf, smul_apply, smul_eq_mul, mul_comm]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
    have hfirst : ∀ j : Fin (m + 1),
        (-1 : ℤ) ^ j.val •
          fderiv ℝ (fun y ↦ koszulDiff x₀ (fun z ↦ f z • α) y (j.removeNth v)) x (v j) =
          (-1 : ℤ) ^ j.val •
            (fderiv ℝ f x (v j) * α (Matrix.vecCons (x - x₀) (j.removeNth v))) +
          f x * α v := fun j ↦ by
      let L : V →L[ℝ] ℝ := (ContinuousAlternatingMap.apply ℝ V ℝ (j.removeNth v)).comp α.curryLeft
      have hL : HasFDerivAt (fun y ↦ L (y - x₀)) L x := by
        have h := L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)
        rwa [ContinuousLinearMap.comp_id] at h
      have hfun : (fun y ↦ koszulDiff x₀ (fun z ↦ f z • α) y (j.removeNth v)) =
          fun y ↦ f y * L (y - x₀) := by ext y; simp [koszulDiff, L]
      rw [hfun, (hdf.hasFDerivAt.fun_mul hL).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, L, ContinuousLinearMap.comp_apply,
        ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
      have halt : (-1 : ℤ) ^ j.val • α (Matrix.vecCons (v j) (j.removeNth v)) = α v := by
        have h1 := α.toAlternatingMap.neg_one_pow_smul_map_insertNth j (v j) (j.removeNth v)
        rw [Fin.insertNth_self_removeNth] at h1
        change (-1 : ℤ) ^ j.val • α.toAlternatingMap (Matrix.vecCons (v j) (j.removeNth v)) =
          α.toAlternatingMap v
        rw [← h1, smul_smul, ← pow_add, Even.neg_one_pow ⟨j.val, rfl⟩, one_smul]
      rw [smul_add, add_comm]
      congr 1
      · rw [mul_comm]
      · calc (-1 : ℤ) ^ j.val • (f x * α (Matrix.vecCons (v j) (j.removeNth v)))
            = f x * ((-1 : ℤ) ^ j.val • α (Matrix.vecCons (v j) (j.removeNth v))) :=
              (mul_smul_comm _ _ _).symm
          _ = f x * α v := by rw [halt]
    rw [h0]
    simp_rw [hfirst, hsucc, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    ring
  · intro u w hu hw ihu ihw
    rw [← homogPolyFormAt_def] at hu hw
    have hdu := (contDiff_of_mem_homogPolyFormAt hu).differentiable (by simp)
    have hdw := (contDiff_of_mem_homogPolyFormAt hw).differentiable (by simp)
    have h1 : extDeriv (koszulDiff x₀ (u + w)) =
        extDeriv (koszulDiff x₀ u) + extDeriv (koszulDiff x₀ w) := funext fun x ↦ by
      rw [koszulDiff_add, extDeriv_add (differentiableAt_koszulDiff (hdu x))
        (differentiableAt_koszulDiff (hdw x)), Pi.add_apply]
    have h2 : koszulDiff x₀ (extDeriv (u + w)) =
        koszulDiff x₀ (extDeriv u) + koszulDiff x₀ (extDeriv w) := by
      rw [show extDeriv (u + w) = extDeriv u + extDeriv w from
        funext fun x ↦ extDeriv_add (hdu x) (hdw x), koszulDiff_add]
    rw [h1, h2, add_add_add_comm, ihu, ihw, smul_add]
  · intro c u _ ihu
    rw [show extDeriv (koszulDiff x₀ (c • u)) = c • extDeriv (koszulDiff x₀ u) from
      funext fun _ ↦ by rw [koszulDiff_smul, extDeriv_smul, Pi.smul_apply],
      show koszulDiff x₀ (extDeriv (c • u)) = c • koszulDiff x₀ (extDeriv u) by
        rw [show extDeriv (c • u) = c • extDeriv u from funext fun _ ↦ extDeriv_smul c u,
          koszulDiff_smul],
      ← smul_add, ihu, smul_comm]

end KoszulAndCartan

/-! ### Section 2: Koszul Spaces and Arnold–Falk–Winther Decompositions -/

section KoszulSpaces

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- The Koszul polynomial subspace
$\mathcal{K}_r^\ell(V, x_0) = \kappa_{x_0}(\mathcal{P}_{r-1}\Lambda^{\ell+1}(V))$ for `r ≥ 1`,
and `⊥` for `r = 0`. -/
def koszulSpace (x₀ : V) : ℕ → (ℓ : ℕ) → Submodule ℝ (V → V [⋀^Fin ℓ]→L[ℝ] ℝ)
  | 0, _ => ⊥
  | r + 1, ℓ => (polyForm V r (ℓ + 1)).map (koszulDiffL x₀ ℓ)

@[simp]
theorem koszulSpace_zero_left (x₀ : V) (ℓ : ℕ) : koszulSpace V x₀ 0 ℓ = ⊥ := rfl

theorem koszulSpace_succ_left (x₀ : V) (r ℓ : ℕ) :
    koszulSpace V x₀ (r + 1) ℓ = (polyForm V r (ℓ + 1)).map (koszulDiffL x₀ ℓ) := rfl

theorem mem_koszulSpace_succ_iff {x₀ : V} {r ℓ : ℕ} {μ : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} :
    μ ∈ koszulSpace V x₀ (r + 1) ℓ ↔ ∃ ω ∈ polyForm V r (ℓ + 1), koszulDiff x₀ ω = μ := by
  simp [koszulSpace_succ_left]

/-- The Koszul space vanishes whenever `Module.finrank ℝ V ≤ ℓ`. -/
theorem koszulSpace_eq_bot_of_finrank_le [FiniteDimensional ℝ V] (x₀ : V) {r ℓ : ℕ}
    (h : Module.finrank ℝ V ≤ ℓ) : koszulSpace V x₀ r ℓ = ⊥ := by
  cases r with
  | zero => rfl
  | succ r =>
    rw [eq_bot_iff]
    rintro μ hμ
    obtain ⟨ω, _, rfl⟩ := mem_koszulSpace_succ_iff.mp hμ
    rw [Submodule.mem_bot]
    ext x v
    have h0 : ω x = 0 := ContinuousAlternatingMap.ext fun u ↦
      (ω x).toAlternatingMap.map_linearDependent u fun hind ↦ by
        have hle := hind.fintype_card_le_finrank; simp only [Fintype.card_fin] at hle; omega
    simp [koszulDiff, h0]

/-- `koszulSpace V x₀ r ℓ` is contained in `polyForm V r ℓ`. -/
theorem koszulSpace_le_polyForm [FiniteDimensional ℝ V] (x₀ : V) (r ℓ : ℕ) :
    koszulSpace V x₀ r ℓ ≤ polyForm V r ℓ := by
  cases r with
  | zero => exact bot_le
  | succ r =>
    rintro _ hμ
    obtain ⟨ω, hω, rfl⟩ := mem_koszulSpace_succ_iff.mp hμ
    exact koszulDiff_mem_polyForm hω

/-- `koszulSpace V x₀ r ℓ` is monotone in the polynomial degree `r`. -/
theorem koszulSpace_mono (x₀ : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (ℓ : ℕ) :
    koszulSpace V x₀ r₁ ℓ ≤ koszulSpace V x₀ r₂ ℓ := by
  cases r₁ with
  | zero => exact bot_le
  | succ s₁ =>
    cases r₂ with
    | zero => omega
    | succ s₂ => exact Submodule.map_mono (polyForm_mono (Nat.succ_le_succ_iff.mp h))

/-- **Injectivity of `extDeriv` on `koszulSpace`**: if `μ ∈ koszulSpace V x₀ r ℓ` and
`extDeriv μ = 0`, then `μ = 0`. -/
theorem eq_zero_of_mem_koszulSpace_of_extDeriv_eq_zero [FiniteDimensional ℝ V] {x₀ : V}
    {r ℓ : ℕ} {μ : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hμ : μ ∈ koszulSpace V x₀ r ℓ) (hd : extDeriv μ = 0) : μ = 0 := by
  cases r with
  | zero => rw [koszulSpace_zero_left, Submodule.mem_bot] at hμ; exact hμ
  | succ s =>
    obtain ⟨ω, hω, rfl⟩ := mem_koszulSpace_succ_iff.mp hμ
    obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyForm x₀ hω
    let ν : Fin (s + 1) → (V → V [⋀^Fin ℓ]→L[ℝ] ℝ) := fun p ↦ koszulDiff x₀ (c p)
    have hν_mem : ∀ p, ν p ∈ homogPolyFormAt V x₀ (p.val + 1) ℓ :=
      fun p ↦ koszulDiff_mem_homogPolyFormAt (hc p)
    have hsum_ν : koszulDiff x₀ (∑ p : Fin (s + 1), c p) = ∑ p : Fin (s + 1), ν p :=
      _root_.map_sum (koszulDiffL x₀ ℓ) c Finset.univ
    rw [hsum_ν] at hd ⊢
    have hd_sum : extDeriv (∑ p : Fin (s + 1), ν p) = ∑ p : Fin (s + 1), extDeriv (ν p) :=
      extDeriv_sum_of_differentiable Finset.univ ν fun p _ ↦
        (contDiff_of_mem_homogPolyFormAt (hν_mem p)).differentiable (by simp)
    have hkd : ∑ p : Fin (s + 1), koszulDiff x₀ (extDeriv (ν p)) = 0 := by
      have hm := _root_.map_sum (koszulDiffL x₀ ℓ) (fun p ↦ extDeriv (ν p)) Finset.univ
      simp only [koszulDiffL_apply] at hm
      rw [← hm, ← hd_sum, hd, koszulDiff_zero]
    have hscaled : ∑ p : Fin (s + 1), ((p.val + 1 + ℓ : ℕ) : ℝ) • ν p = 0 := by
      rw [← hkd]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      cases ℓ with
      | zero => simpa using (koszulDiff_extDeriv_of_mem_homogPolyFormAt_zero (hν_mem p)).symm
      | succ m =>
        have hcart := extDeriv_koszulDiff_add_koszulDiff_extDeriv (hν_mem p)
        rw [show koszulDiff x₀ (ν p) = 0 from koszulDiff_koszulDiff x₀ (c p),
          extDeriv_zero_form_kt, zero_add] at hcart
        exact hcart.symm
    let g : ℕ → (V → V [⋀^Fin ℓ]→L[ℝ] ℝ) := fun k ↦
      if hk : 0 < k ∧ k ≤ s + 1 then ((k + ℓ : ℕ) : ℝ) • ν ⟨k - 1, by omega⟩ else 0
    have hsum_g : ∑ k ∈ Finset.Icc 1 (s + 1), g k = 0 := by
      rw [← hscaled]
      symm
      refine Finset.sum_bij (fun p _ ↦ p.val + 1)
        (fun p _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, p.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
        (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) fun p _ ↦ ?_
      have hk : 0 < p.val + 1 ∧ p.val + 1 ≤ s + 1 := ⟨Nat.succ_pos _, p.isLt⟩
      simp [g, hk]
    have hg_mem : ∀ k ∈ Finset.Icc 1 (s + 1), g k ∈ homogPolyFormAt V x₀ k ℓ := by
      intro k hk
      have hkr : 0 < k ∧ k ≤ s + 1 := Finset.mem_Icc.mp hk
      simp only [g, hkr]
      refine Submodule.smul_mem _ _ ?_
      have hmem := hν_mem ⟨k - 1, by omega⟩
      rwa [show k - 1 + 1 = k by omega] at hmem
    have hind := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (iSupIndep_homogPolyFormAt (V := V) x₀ ℓ) (Finset.Icc 1 (s + 1)) g hg_mem hsum_g
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp0 := hind (p.val + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, p.isLt⟩)
    have hk : 0 < p.val + 1 ∧ p.val + 1 ≤ s + 1 := ⟨Nat.succ_pos _, p.isLt⟩
    simp only [g, hk, Nat.add_sub_cancel, Fin.eta] at hp0
    exact (smul_eq_zero.mp hp0).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- **Arnold–Falk–Winther direct sum in degree `0` (span)**. -/
theorem polyForm_zero_sup_koszulSpace_zero [FiniteDimensional ℝ V] (x₀ : V) (r : ℕ) :
    polyForm V 0 0 ⊔ koszulSpace V x₀ r 0 = polyForm V r 0 := by
  refine le_antisymm (sup_le (polyForm_mono (Nat.zero_le r)) (koszulSpace_le_polyForm x₀ r 0)) ?_
  intro ω hω
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyForm x₀ hω
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  rcases hval : p.val with _ | q
  · have hc0 : c p ∈ homogPolyFormAt V x₀ 0 0 := by have h := hc p; rwa [hval] at h
    exact Submodule.mem_sup_left (homogPolyFormAt_le_polyForm x₀ le_rfl hc0)
  · have hcq : c p ∈ homogPolyFormAt V x₀ (q + 1) 0 := by have h := hc p; rwa [hval] at h
    cases r with
    | zero => omega
    | succ s =>
      have hrep : c p = koszulDiff x₀ (((q + 1 : ℕ) : ℝ)⁻¹ • extDeriv (c p)) := by
        rw [koszulDiff_smul, koszulDiff_extDeriv_of_mem_homogPolyFormAt_zero hcq,
          inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q))]
      exact Submodule.mem_sup_right (mem_koszulSpace_succ_iff.mpr ⟨_, Submodule.smul_mem _ _
        (homogPolyFormAt_le_polyForm x₀ (by omega) (extDeriv_mem_homogPolyFormAt hcq)), hrep.symm⟩)

/-- **Arnold–Falk–Winther direct sum in degree `0` (disjointness)**. -/
theorem disjoint_polyForm_zero_koszulSpace_zero [FiniteDimensional ℝ V] (x₀ : V) (r : ℕ) :
    Disjoint (polyForm V 0 0) (koszulSpace V x₀ r 0) :=
  Submodule.disjoint_def.mpr fun _ h0 hk ↦
    eq_zero_of_mem_koszulSpace_of_extDeriv_eq_zero hk (extDeriv_eq_zero_of_mem_polyForm_zero h0)

/-- **Arnold–Falk–Winther direct sum in positive degree (span)**. -/
theorem range_extDerivPolyL_sup_koszulSpace [FiniteDimensional ℝ V] (x₀ : V) (r m : ℕ) :
    LinearMap.range (extDerivPolyL V (r + 1) m) ⊔ koszulSpace V x₀ r (m + 1) =
      polyForm V r (m + 1) := by
  refine le_antisymm (sup_le (by rintro _ ⟨η, rfl⟩; exact extDeriv_mem_polyForm η.2)
    (koszulSpace_le_polyForm x₀ r (m + 1))) ?_
  intro ω hω
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyForm x₀ hω
  refine Submodule.sum_mem _ fun p _ ↦ ?_
  let invs : ℝ := ((p.val + (m + 1) : ℕ) : ℝ)⁻¹
  have hrep : c p = extDeriv (invs • koszulDiff x₀ (c p)) +
      koszulDiff x₀ (invs • extDeriv (c p)) := by
    rw [show extDeriv (invs • koszulDiff x₀ (c p)) = invs • extDeriv (koszulDiff x₀ (c p)) from
        funext fun _ ↦ extDeriv_smul invs _, koszulDiff_smul, ← smul_add,
      extDeriv_koszulDiff_add_koszulDiff_extDeriv (hc p),
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr (by omega))]
  rw [hrep]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨⟨_, Submodule.smul_mem _ _
    (koszulDiff_mem_polyForm (homogPolyFormAt_le_polyForm x₀ (Nat.lt_succ_iff.mp p.isLt)
      (hc p)))⟩, rfl⟩) ?_
  rcases hval : p.val with _ | q
  · have hc0 : c p ∈ homogPolyFormAt V x₀ 0 (m + 1) := hval ▸ hc p
    rw [extDeriv_eq_zero_of_mem_homogPolyFormAt_zero hc0, smul_zero, koszulDiff_zero]
    exact Submodule.zero_mem _
  · cases r with
    | zero => omega
    | succ s =>
      exact Submodule.mem_sup_right (mem_koszulSpace_succ_iff.mpr ⟨_, Submodule.smul_mem _ _
        (homogPolyFormAt_le_polyForm x₀ (by omega)
          (extDeriv_mem_homogPolyFormAt (hval ▸ hc p))), rfl⟩)

/-- **Arnold–Falk–Winther direct sum in positive degree (disjointness)**. -/
theorem disjoint_range_extDerivPolyL_koszulSpace [FiniteDimensional ℝ V] (x₀ : V) (r m : ℕ) :
    Disjoint (LinearMap.range (extDerivPolyL V (r + 1) m)) (koszulSpace V x₀ r (m + 1)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨η, rfl⟩ hk
  exact eq_zero_of_mem_koszulSpace_of_extDeriv_eq_zero hk (extDeriv_extDeriv_of_mem_polyForm η.2)

/-- **`dP = d(κP)`**: every exterior derivative of a polynomial form is the exterior derivative
of a Koszul form. -/
theorem exists_mem_koszulSpace_extDeriv_eq [FiniteDimensional ℝ V] (x₀ : V) {r ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ polyForm V r ℓ) :
    ∃ μ ∈ koszulSpace V x₀ r ℓ, extDeriv ω = extDeriv μ := by
  cases ℓ with
  | zero =>
    rw [← polyForm_zero_sup_koszulSpace_zero x₀ r] at hω
    obtain ⟨η, hη, μ, hμ, rfl⟩ := Submodule.mem_sup.mp hω
    refine ⟨μ, hμ, funext fun x ↦ ?_⟩
    rw [extDeriv_add ((contDiff_of_mem_polyForm hη).differentiable (by simp) x)
      ((contDiff_of_mem_polyForm (koszulSpace_le_polyForm x₀ r 0 hμ)).differentiable (by simp) x)]
    simp [extDeriv_eq_zero_of_mem_polyForm_zero hη]
  | succ m =>
    rw [← range_extDerivPolyL_sup_koszulSpace x₀ r m] at hω
    obtain ⟨_, ⟨η, rfl⟩, μ, hμ, rfl⟩ := Submodule.mem_sup.mp hω
    refine ⟨μ, hμ, funext fun x ↦ ?_⟩
    rw [extDerivPolyL_apply,
      extDeriv_add
        ((contDiff_of_mem_polyForm (extDeriv_mem_polyForm η.2)).differentiable (by simp) x)
        ((contDiff_of_mem_polyForm
          (koszulSpace_le_polyForm x₀ r (m + 1) hμ)).differentiable (by simp) x)]
    simp [extDeriv_extDeriv_of_mem_polyForm η.2]

variable (V) in
/-- General direct-sum isomorphism
$\mathcal{K}_{r_1}^m(V, x_0) \times \mathcal{K}_{r_2}^{m+1}(V, x_0) \simeq
d(\mathcal{P}_{r_1}\Lambda^m(V)) \oplus \mathcal{K}_{r_2}^{m+1}(V, x_0)$ via `(μ, ν) ↦ dμ + ν`. -/
def koszulDirectSumEquiv [FiniteDimensional ℝ V] (x₀ : V) (r₁ r₂ m : ℕ) :
    (koszulSpace V x₀ r₁ m × koszulSpace V x₀ r₂ (m + 1)) ≃ₗ[ℝ]
      ↥(LinearMap.range (extDerivPolyL V r₁ m) ⊔ koszulSpace V x₀ r₂ (m + 1)) :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ ⟨extDeriv p.1.1 + p.2.1, Submodule.add_mem _
        (Submodule.mem_sup_left
          (⟨⟨p.1.1, koszulSpace_le_polyForm x₀ r₁ m p.1.2⟩, rfl⟩ :
            extDeriv p.1.1 ∈ LinearMap.range (extDerivPolyL V r₁ m)))
        (Submodule.mem_sup_right p.2.2)⟩
      map_add' := fun p q ↦ Subtype.ext <| funext fun x ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply]
        rw [extDeriv_add
          ((contDiff_of_mem_polyForm (koszulSpace_le_polyForm x₀ r₁ m p.1.2)).differentiable
            (by simp) x)
          ((contDiff_of_mem_polyForm (koszulSpace_le_polyForm x₀ r₁ m q.1.2)).differentiable
            (by simp) x)]
        abel
      map_smul' := fun c p ↦ Subtype.ext <| funext fun x ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, Pi.add_apply, Pi.smul_apply,
          RingHom.id_apply, extDeriv_smul, smul_add] }
    ⟨by
      intro ⟨μ₁, ν₁⟩ ⟨μ₂, ν₂⟩ h
      have hval : extDeriv (μ₁.1 - μ₂.1) + (ν₁.1 - ν₂.1) = 0 := by
        have h1 := (contDiff_of_mem_polyForm
          (koszulSpace_le_polyForm x₀ r₁ m μ₁.2)).differentiable (by simp)
        have h2 := (contDiff_of_mem_polyForm
          (koszulSpace_le_polyForm x₀ r₁ m μ₂.2)).differentiable (by simp)
        have heq : extDeriv μ₁.1 + ν₁.1 = extDeriv μ₂.1 + ν₂.1 := congrArg Subtype.val h
        ext x v
        have hsub : extDeriv (μ₁.1 - μ₂.1) x = extDeriv μ₁.1 x - extDeriv μ₂.1 x := by
          rw [sub_eq_add_neg, extDeriv_add (h1 x) (h2 x).neg,
            show -μ₂.1 = (-1 : ℝ) • μ₂.1 by simp, extDeriv_smul, neg_one_smul, ← sub_eq_add_neg]
        have hx := congrArg (fun f : V → V [⋀^Fin (m + 1)]→L[ℝ] ℝ ↦ f x v) heq
        have h0v : (0 : V [⋀^Fin (m + 1)]→L[ℝ] ℝ) v = 0 := rfl
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, ContinuousAlternatingMap.add_apply,
          ContinuousAlternatingMap.sub_apply, hsub, h0v] at hx ⊢
        linarith
      have hν : ν₁.1 - ν₂.1 = 0 := by
        have hdisj : Disjoint (LinearMap.range (extDerivPolyL V r₁ m))
            (koszulSpace V x₀ r₂ (m + 1)) := by
          rw [Submodule.disjoint_def]; rintro _ ⟨η, rfl⟩ hk
          exact eq_zero_of_mem_koszulSpace_of_extDeriv_eq_zero hk
            (extDeriv_extDeriv_of_mem_polyForm η.2)
        have hmem1 : ν₁.1 - ν₂.1 ∈ LinearMap.range (extDerivPolyL V r₁ m) := by
          refine ⟨⟨-(μ₁.1 - μ₂.1), Submodule.neg_mem _ (koszulSpace_le_polyForm x₀ r₁ m
            (Submodule.sub_mem _ μ₁.2 μ₂.2))⟩, ?_⟩
          have hneg : extDeriv (-(μ₁.1 - μ₂.1)) = -extDeriv (μ₁.1 - μ₂.1) := funext fun x ↦ by
            rw [show -(μ₁.1 - μ₂.1) = (-1 : ℝ) • (μ₁.1 - μ₂.1) by simp, extDeriv_smul,
              neg_one_smul]; rfl
          rw [extDerivPolyL_apply, hneg]; exact (eq_neg_of_add_eq_zero_right hval).symm
        exact Submodule.disjoint_def.mp hdisj _ hmem1 (Submodule.sub_mem _ ν₁.2 ν₂.2)
      rw [hν, add_zero] at hval
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp (eq_zero_of_mem_koszulSpace_of_extDeriv_eq_zero
        (Submodule.sub_mem _ μ₁.2 μ₂.2) hval))) (Subtype.ext (sub_eq_zero.mp hν)),
    by
      rintro ⟨ω, hω⟩
      obtain ⟨_, ⟨η, rfl⟩, ν, hν, rfl⟩ := Submodule.mem_sup.mp hω
      obtain ⟨μ, hμ, hdeq⟩ := exists_mem_koszulSpace_extDeriv_eq x₀ η.2
      exact ⟨(⟨μ, hμ⟩, ⟨ν, hν⟩), Subtype.ext (by simp [hdeq])⟩⟩

@[simp]
theorem koszulDirectSumEquiv_apply [FiniteDimensional ℝ V] (x₀ : V) (r₁ r₂ m : ℕ)
    (p : koszulSpace V x₀ r₁ m × koszulSpace V x₀ r₂ (m + 1)) :
    (koszulDirectSumEquiv V x₀ r₁ r₂ m p : V → V [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      extDeriv p.1.1 + p.2.1 := rfl

variable (V) in
/-- **Arnold–Falk–Winther isomorphism**:
$\mathcal{K}_{r+1}^m(V, x_0) \times \mathcal{K}_r^{m+1}(V, x_0) \simeq
\mathcal{P}_r\Lambda^{m+1}(V)$ via `(μ, ν) ↦ dμ + ν`. -/
def polyFormKoszulEquiv [FiniteDimensional ℝ V] (x₀ : V) (r m : ℕ) :
    (koszulSpace V x₀ (r + 1) m × koszulSpace V x₀ r (m + 1)) ≃ₗ[ℝ] polyForm V r (m + 1) :=
  (koszulDirectSumEquiv V x₀ (r + 1) r m).trans
    (LinearEquiv.ofEq _ _ (range_extDerivPolyL_sup_koszulSpace x₀ r m))

@[simp]
theorem polyFormKoszulEquiv_apply [FiniteDimensional ℝ V] (x₀ : V) (r m : ℕ)
    (p : koszulSpace V x₀ (r + 1) m × koszulSpace V x₀ r (m + 1)) :
    (polyFormKoszulEquiv V x₀ r m p : V → V [⋀^Fin (m + 1)]→L[ℝ] ℝ) = extDeriv p.1.1 + p.2.1 :=
  rfl

end KoszulSpaces

/-! ### Section 3: Trimmed Polynomial Spaces -/

section TrimmedPolyForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- The trimmed polynomial differential form space $\mathcal{P}_r^-\Lambda^\ell(V, x_0)$. -/
def trimmedPolyForm (x₀ : V) (r : ℕ) : (ℓ : ℕ) → Submodule ℝ (V → V [⋀^Fin ℓ]→L[ℝ] ℝ)
  | 0 => polyForm V r 0
  | m + 1 => LinearMap.range (extDerivPolyL V r m) ⊔ koszulSpace V x₀ r (m + 1)

@[simp]
theorem trimmedPolyForm_zero_deg (x₀ : V) (r : ℕ) :
    trimmedPolyForm V x₀ r 0 = polyForm V r 0 := rfl

theorem trimmedPolyForm_succ_deg (x₀ : V) (r m : ℕ) :
    trimmedPolyForm V x₀ r (m + 1) =
      LinearMap.range (extDerivPolyL V r m) ⊔ koszulSpace V x₀ r (m + 1) := rfl

@[simp]
theorem trimmedPolyForm_zero_order_succ (x₀ : V) (m : ℕ) :
    trimmedPolyForm V x₀ 0 (m + 1) = ⊥ := by
  rw [trimmedPolyForm_succ_deg, koszulSpace_zero_left, sup_bot_eq, eq_bot_iff]
  rintro _ ⟨η, rfl⟩
  rw [Submodule.mem_bot]
  exact extDeriv_eq_zero_of_mem_polyForm_zero η.2

/-- Every trimmed polynomial space of order `r` is contained in `polyForm V r ℓ`. -/
theorem trimmedPolyForm_le_polyForm [FiniteDimensional ℝ V] (x₀ : V) (r ℓ : ℕ) :
    trimmedPolyForm V x₀ r ℓ ≤ polyForm V r ℓ := by
  cases ℓ with
  | zero => exact le_rfl
  | succ m =>
    refine sup_le ?_ (koszulSpace_le_polyForm x₀ r (m + 1))
    rintro _ ⟨η, rfl⟩
    cases r with
    | zero =>
      rw [extDerivPolyL_apply, extDeriv_eq_zero_of_mem_polyForm_zero η.2]
      exact Submodule.zero_mem _
    | succ s => exact polyForm_mono (Nat.le_succ s) (extDeriv_mem_polyForm η.2)

/-- `polyForm V r ℓ` is contained in `trimmedPolyForm V x₀ (r + 1) ℓ`. -/
theorem polyForm_le_trimmedPolyForm_succ [FiniteDimensional ℝ V] (x₀ : V) (r ℓ : ℕ) :
    polyForm V r ℓ ≤ trimmedPolyForm V x₀ (r + 1) ℓ := by
  cases ℓ with
  | zero => exact polyForm_mono (Nat.le_succ r)
  | succ m =>
    rw [← range_extDerivPolyL_sup_koszulSpace x₀ r m, trimmedPolyForm_succ_deg]
    exact sup_le_sup_left (koszulSpace_mono x₀ (Nat.le_succ r) (m + 1)) _

/-- $\mathcal{P}_{r+1}^-\Lambda^\ell(V, x_0) = \mathcal{P}_r\Lambda^\ell(V) +
\mathcal{K}_{r+1}^\ell(V, x_0)$. -/
theorem trimmedPolyForm_succ_eq_sup [FiniteDimensional ℝ V] (x₀ : V) (r ℓ : ℕ) :
    trimmedPolyForm V x₀ (r + 1) ℓ = polyForm V r ℓ ⊔ koszulSpace V x₀ (r + 1) ℓ := by
  cases ℓ with
  | zero =>
    refine le_antisymm ?_
      (sup_le (polyForm_mono (Nat.le_succ r)) (koszulSpace_le_polyForm x₀ (r + 1) 0))
    rw [trimmedPolyForm_zero_deg, ← polyForm_zero_sup_koszulSpace_zero x₀ (r + 1)]
    exact sup_le_sup_right (polyForm_mono (Nat.zero_le r)) _
  | succ m =>
    rw [← range_extDerivPolyL_sup_koszulSpace x₀ r m, sup_assoc,
      sup_eq_right.mpr (koszulSpace_mono x₀ (Nat.le_succ r) (m + 1)), trimmedPolyForm_succ_deg]

/-- In top degree `ℓ = dim V = m + 1`, the trimmed space $\mathcal{P}_{r+1}^-\Lambda^{m+1}$
coincides with $\mathcal{P}_r\Lambda^{m+1}$. -/
theorem trimmedPolyForm_top_degree [FiniteDimensional ℝ V] (x₀ : V) (r m : ℕ)
    (hdim : Module.finrank ℝ V = m + 1) :
    trimmedPolyForm V x₀ (r + 1) (m + 1) = polyForm V r (m + 1) := by
  rw [trimmedPolyForm_succ_eq_sup, koszulSpace_eq_bot_of_finrank_le x₀ hdim.le, sup_bot_eq]

variable (V) in
/-- **Trimmed Arnold–Falk–Winther isomorphism**:
$\mathcal{K}_r^m(V, x_0) \times \mathcal{K}_r^{m+1}(V, x_0) \simeq
\mathcal{P}_r^-\Lambda^{m+1}(V, x_0)$ via `(μ, ν) ↦ dμ + ν`. -/
def trimmedPolyFormKoszulEquiv [FiniteDimensional ℝ V] (x₀ : V) (r m : ℕ) :
    (koszulSpace V x₀ r m × koszulSpace V x₀ r (m + 1)) ≃ₗ[ℝ]
      trimmedPolyForm V x₀ r (m + 1) :=
  koszulDirectSumEquiv V x₀ r r m

@[simp]
theorem trimmedPolyFormKoszulEquiv_apply [FiniteDimensional ℝ V] (x₀ : V) (r m : ℕ)
    (p : koszulSpace V x₀ r m × koszulSpace V x₀ r (m + 1)) :
    (trimmedPolyFormKoszulEquiv V x₀ r m p : V → V [⋀^Fin (m + 1)]→L[ℝ] ℝ) =
      extDeriv p.1.1 + p.2.1 := rfl

/-- The exterior derivative maps `trimmedPolyForm V x₀ (r + 1) ℓ` into `polyForm V r (ℓ + 1)`. -/
theorem extDeriv_mem_polyForm_of_mem_trimmed [FiniteDimensional ℝ V] {x₀ : V} {r ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ trimmedPolyForm V x₀ (r + 1) ℓ) :
    extDeriv ω ∈ polyForm V r (ℓ + 1) :=
  extDeriv_mem_polyForm (trimmedPolyForm_le_polyForm x₀ (r + 1) ℓ hω)

/-- The trimmed polynomial spaces form a subcomplex under `extDeriv`. -/
theorem extDeriv_mem_trimmedPolyForm [FiniteDimensional ℝ V] {x₀ : V} {r ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ trimmedPolyForm V x₀ r ℓ) :
    extDeriv ω ∈ trimmedPolyForm V x₀ r (ℓ + 1) :=
  Submodule.mem_sup_left ⟨⟨ω, trimmedPolyForm_le_polyForm x₀ r ℓ hω⟩, rfl⟩

end TrimmedPolyForm

/-! ### Section 4: Affine Pullback (Trace) and Preservation of Trimmed Spaces -/

section AffinePullback

variable {U W V : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pullback of a differential `ℓ`-form along the affine map `y ↦ a + ι y`. -/
def affinePullback {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V) (ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    W → W [⋀^Fin ℓ]→L[ℝ] ℝ :=
  fun y ↦ (ω (a + ι y)).compContinuousLinearMap ι

theorem affinePullback_def {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V) (ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    affinePullback a ι ω = fun y ↦ (ω (a + ι y)).compContinuousLinearMap ι := rfl

@[simp]
theorem affinePullback_apply {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V) (ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) (y : W) :
    affinePullback a ι ω y = (ω (a + ι y)).compContinuousLinearMap ι := rfl

@[simp]
theorem affinePullback_id {ℓ : ℕ} (ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    affinePullback (0 : V) (ContinuousLinearMap.id ℝ V) ω = ω := by
  ext x v; simp [affinePullback]

/-- Functoriality of affine pullback under composition of affine maps. -/
theorem affinePullback_comp {ℓ : ℕ} (a₁ : V) (ι₁ : W →L[ℝ] V) (a₂ : W) (ι₂ : U →L[ℝ] W)
    (ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    affinePullback a₂ ι₂ (affinePullback a₁ ι₁ ω) =
      affinePullback (a₁ + ι₁ a₂) (ι₁.comp ι₂) ω := by
  ext z u; simp [affinePullback, add_assoc]

@[simp]
theorem affinePullback_zero {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V) :
    affinePullback a ι (0 : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) = 0 := by ext y v; simp [affinePullback]

@[simp]
theorem affinePullback_add {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V) (ω₁ ω₂ : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    affinePullback a ι (ω₁ + ω₂) = affinePullback a ι ω₁ + affinePullback a ι ω₂ := by
  ext y v; simp [affinePullback]

@[simp]
theorem affinePullback_smul {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V) (c : ℝ)
    (ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ) :
    affinePullback a ι (c • ω) = c • affinePullback a ι ω := by ext y v; simp [affinePullback]

/-- Affine pullback commutes pointwise with the wedge product of differential forms. -/
theorem affinePullback_wedge {k l : ℕ} (a : V) (ι : W →L[ℝ] V)
    (ω₁ : V → V [⋀^Fin k]→L[ℝ] ℝ) (ω₂ : V → V [⋀^Fin l]→L[ℝ] ℝ) :
    affinePullback a ι (fun x ↦ (ω₁ x).wedge (ω₂ x)) =
      fun y ↦ (affinePullback a ι ω₁ y).wedge (affinePullback a ι ω₂ y) := by
  ext y v; simp [affinePullback]

/-- Exterior derivative commutes with affine pullback at any point where `ω` is differentiable. -/
theorem extDeriv_affinePullback_apply {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V)
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} {y : W} (hω : DifferentiableAt ℝ ω (a + ι y)) :
    extDeriv (affinePullback a ι ω) y = affinePullback a ι (extDeriv ω) y := by
  let f : W → V := fun z ↦ a + ι z
  have hfd : ∀ z, fderiv ℝ f z = ι := fun z ↦
    ((hasFDerivAt_const a z).add ι.hasFDerivAt).fderiv.trans (by simp)
  have hpull := extDeriv_pullback (f := f) (r := ⊤) hω
    (contDiff_const.add ι.contDiff).contDiffAt le_top
  simp_rw [hfd] at hpull; exact hpull

/-- Exterior derivative commutes globally with affine pullback on differentiable forms. -/
theorem extDeriv_affinePullback {ℓ : ℕ} (a : V) (ι : W →L[ℝ] V)
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : Differentiable ℝ ω) :
    extDeriv (affinePullback a ι ω) = affinePullback a ι (extDeriv ω) :=
  funext fun y ↦ extDeriv_affinePullback_apply a ι (hω (a + ι y))

private theorem affinePullback_mem_polyScalar (a : V) (ι : W →L[ℝ] V) {r : ℕ} {f : V → ℝ}
    (hf : f ∈ polyScalar V r) : (fun y ↦ f (a + ι y)) ∈ polyScalar W r := by
  obtain ⟨c, hc, rfl⟩ := exists_homog_decomp_of_mem_polyScalar a hf
  rw [show (fun y ↦ (∑ p : Fin (r + 1), c p) (a + ι y)) =
      ∑ p : Fin (r + 1), fun y ↦ c p (a + ι y) by ext; simp]
  refine Submodule.sum_mem _ fun p _ ↦
    homogPolyScalarAt_le_polyScalar 0 (Nat.lt_succ_iff.mp p.isLt) ?_
  have hcp := hc p
  rw [homogPolyScalarAt_def] at hcp
  refine Submodule.span_induction ?_ (homogPolyScalarAt W 0 p.val).zero_mem
    (fun _ _ _ _ hu hw ↦ Submodule.add_mem _ hu hw)
    (fun s _ _ hu ↦ Submodule.smul_mem _ s hu) hcp
  rintro _ ⟨L, rfl⟩; simpa using prod_mem_homogPolyScalarAt (0 : W) (fun i ↦ (L i).comp ι)

/-- Affine pullback preserves polynomial differential forms of degree at most `r`. -/
theorem affinePullback_mem_polyForm (a : V) (ι : W →L[ℝ] V) {r ℓ : ℕ}
    {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ} (hω : ω ∈ polyForm V r ℓ) :
    affinePullback a ι ω ∈ polyForm W r ℓ := by
  rw [polyForm_def] at hω
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hu hw ↦ by rw [affinePullback_add]; exact Submodule.add_mem _ hu hw)
    (fun c _ _ hu ↦ by rw [affinePullback_smul]; exact Submodule.smul_mem _ c hu) hω
  rintro _ ⟨f, hf, α, rfl⟩
  exact (show affinePullback a ι (fun x ↦ f x • α) =
    fun y ↦ f (a + ι y) • α.compContinuousLinearMap ι by ext y v; simp [affinePullback]) ▸
    smul_mem_polyForm (affinePullback_mem_polyScalar a ι hf) _

/-- **Trace preservation for trimmed polynomial spaces (`lem:traces.trimmed`)**:
affine pullback maps `trimmedPolyForm V x₀ r ℓ` into `trimmedPolyForm W y₀ r ℓ`. -/
theorem affinePullback_mem_trimmedPolyForm [FiniteDimensional ℝ W] (x₀ : V) (y₀ : W)
    (a : V) (ι : W →L[ℝ] V) {r ℓ : ℕ} {ω : V → V [⋀^Fin ℓ]→L[ℝ] ℝ}
    (hω : ω ∈ trimmedPolyForm V x₀ r ℓ) :
    affinePullback a ι ω ∈ trimmedPolyForm W y₀ r ℓ := by
  cases ℓ with
  | zero => exact affinePullback_mem_polyForm a ι hω
  | succ m =>
    obtain ⟨_, ⟨η, rfl⟩, ω₂, hω₂, rfl⟩ := Submodule.mem_sup.mp hω
    rw [affinePullback_add]
    refine Submodule.add_mem _ ?_ ?_
    · rw [extDerivPolyL_apply, ← extDeriv_affinePullback a ι
        ((contDiff_of_mem_polyForm η.2).differentiable (by simp))]
      exact Submodule.mem_sup_left ⟨⟨_, affinePullback_mem_polyForm a ι η.2⟩, rfl⟩
    · cases r with
      | zero =>
        rw [koszulSpace_zero_left, Submodule.mem_bot] at hω₂
        rw [hω₂, affinePullback_zero]; exact Submodule.zero_mem _
      | succ s =>
        obtain ⟨ξ, hξ, rfl⟩ := mem_koszulSpace_succ_iff.mp hω₂
        let c₀ : V := a + ι y₀ - x₀
        let ξ_c : V → V [⋀^Fin (m + 1)]→L[ℝ] ℝ := fun x ↦ (ξ x).curryLeft c₀
        have hsplit : affinePullback a ι (koszulDiff x₀ ξ) =
            affinePullback a ι ξ_c + koszulDiff y₀ (affinePullback a ι ξ) := by
          ext y v
          have hvec : a + ι y - x₀ = c₀ + ι (y - y₀) := by simp only [c₀, map_sub]; abel
          simp only [affinePullback_apply, koszulDiff_apply, ξ_c, Pi.add_apply,
            ContinuousAlternatingMap.add_apply,
            ContinuousAlternatingMap.compContinuousLinearMap_apply, hvec, map_add,
            ContinuousAlternatingMap.curryLeft_compContinuousLinearMap]
        rw [hsplit]
        have hξc : ξ_c ∈ polyForm V s (m + 1) := linearMap_comp_mem_polyForm
          { toFun := fun α ↦ α.curryLeft c₀, map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl } hξ
        exact Submodule.add_mem _
          (polyForm_le_trimmedPolyForm_succ y₀ s (m + 1) (affinePullback_mem_polyForm a ι hξc))
          (Submodule.mem_sup_right
            (mem_koszulSpace_succ_iff.mpr ⟨_, affinePullback_mem_polyForm a ι hξ, rfl⟩))

/-- **Basepoint independence**: `trimmedPolyForm V x₀ r ℓ` is independent of `x₀`. -/
theorem trimmedPolyForm_eq_of_basepoint [FiniteDimensional ℝ V] (x₀ x₁ : V) (r ℓ : ℕ) :
    trimmedPolyForm V x₀ r ℓ = trimmedPolyForm V x₁ r ℓ :=
  le_antisymm
    (fun _ hω ↦ by
      simpa using affinePullback_mem_trimmedPolyForm x₀ x₁ (0 : V) (ContinuousLinearMap.id ℝ V) hω)
    (fun _ hω ↦ by
      simpa using affinePullback_mem_trimmedPolyForm x₁ x₀ (0 : V) (ContinuousLinearMap.id ℝ V) hω)

end AffinePullback

/-! ### Section 5: Non-Vacuity Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private def coordOneForm2 (i : Fin 2) : E2 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E2 ℝ (0 : Fin 1) (EuclideanSpace.proj i)

private def witnessKoszulForm2 : E2 → E2 [⋀^Fin 1]→L[ℝ] ℝ :=
  koszulDiff (0 : E2) (fun _ ↦ (coordOneForm2 0).wedge (coordOneForm2 1))

private def witnessNonTrimmedForm2 : E2 → E2 [⋀^Fin 1]→L[ℝ] ℝ :=
  fun x ↦ (EuclideanSpace.proj (0 : Fin 2) x) • coordOneForm2 0

/-- Non-vacuity: $\mathcal{K}_1^1(\mathbb{R}^2, 0)$ is nontrivial. -/
theorem koszulSpace_euclideanFin2_ne_bot :
    koszulSpace (EuclideanSpace ℝ (Fin 2)) 0 1 1 ≠ ⊥ := by
  intro hbot
  have hmem : witnessKoszulForm2 ∈ koszulSpace (EuclideanSpace ℝ (Fin 2)) 0 1 1 :=
    mem_koszulSpace_succ_iff.mpr ⟨_, const_mem_polyForm 0 _, rfl⟩
  rw [hbot, Submodule.mem_bot] at hmem
  let e0 : E2 := EuclideanSpace.single 0 1
  let e1 : E2 := EuclideanSpace.single 1 1
  have hval := congrArg (fun ω : E2 → E2 [⋀^Fin 1]→L[ℝ] ℝ ↦ ω e0 ![e1]) hmem
  have h1 : witnessKoszulForm2 e0 ![e1] = 1 := by
    simp [witnessKoszulForm2, koszulDiff, coordOneForm2, e0, e1]
  rw [h1] at hval; simp at hval

/-- Strict inclusion
$\mathcal{P}_0\Lambda^1(\mathbb{R}^2) < \mathcal{P}_1^-\Lambda^1(\mathbb{R}^2)$. -/
theorem polyForm_lt_trimmedPolyForm_euclideanFin2 :
    polyForm (EuclideanSpace ℝ (Fin 2)) 0 1 <
      trimmedPolyForm (EuclideanSpace ℝ (Fin 2)) 0 1 1 := by
  refine lt_of_le_of_ne (polyForm_le_trimmedPolyForm_succ 0 0 1) fun heq ↦ ?_
  have hmem : witnessKoszulForm2 ∈ polyForm (EuclideanSpace ℝ (Fin 2)) 0 1 := by
    rw [heq]
    exact Submodule.mem_sup_right (mem_koszulSpace_succ_iff.mpr ⟨_, const_mem_polyForm 0 _, rfl⟩)
  obtain ⟨α, hα⟩ := mem_polyForm_zero_iff.mp hmem
  let e0 : E2 := EuclideanSpace.single 0 1
  let e1 : E2 := EuclideanSpace.single 1 1
  have h0 : witnessKoszulForm2 0 ![e1] = α ![e1] := congrArg (fun ω ↦ ω 0 ![e1]) hα
  have h1 : witnessKoszulForm2 e0 ![e1] = α ![e1] := congrArg (fun ω ↦ ω e0 ![e1]) hα
  have h0' : witnessKoszulForm2 0 ![e1] = 0 := by simp [witnessKoszulForm2, koszulDiff]
  have h1' : witnessKoszulForm2 e0 ![e1] = 1 := by
    simp [witnessKoszulForm2, koszulDiff, coordOneForm2, e0, e1]
  linarith

/-- Strict inclusion
$\mathcal{P}_1^-\Lambda^1(\mathbb{R}^2) < \mathcal{P}_1\Lambda^1(\mathbb{R}^2)$. -/
theorem trimmedPolyForm_lt_polyForm_euclideanFin2 :
    trimmedPolyForm (EuclideanSpace ℝ (Fin 2)) 0 1 1 <
      polyForm (EuclideanSpace ℝ (Fin 2)) 1 1 := by
  refine lt_of_le_of_ne (trimmedPolyForm_le_polyForm 0 1 1) fun heq ↦ ?_
  have hmem : witnessNonTrimmedForm2 ∈ trimmedPolyForm (EuclideanSpace ℝ (Fin 2)) 0 1 1 := by
    rw [heq]
    exact smul_mem_polyForm (homogPolyScalarAt_le_polyScalar 0 le_rfl (by
      simpa using prod_mem_homogPolyScalarAt (0 : E2)
        (fun _ : Fin 1 ↦ EuclideanSpace.proj (0 : Fin 2)))) (coordOneForm2 0)
  rw [trimmedPolyForm_succ_eq_sup] at hmem
  obtain ⟨c, hc, μ, hμ, hsum⟩ := Submodule.mem_sup.mp hmem
  obtain ⟨α, rfl⟩ := mem_polyForm_zero_iff.mp hc
  obtain ⟨η, _, rfl⟩ := mem_koszulSpace_succ_iff.mp hμ
  let e0 : E2 := EuclideanSpace.single 0 1
  have h0 := congrArg (fun ω : E2 → E2 [⋀^Fin 1]→L[ℝ] ℝ ↦ ω 0 ![e0]) hsum
  have h1 := congrArg (fun ω : E2 → E2 [⋀^Fin 1]→L[ℝ] ℝ ↦ ω e0 ![e0]) hsum
  have hμ0 : koszulDiff (0 : E2) η 0 ![e0] = 0 := by simp [koszulDiff]
  have hμ1 : koszulDiff (0 : E2) η e0 ![e0] = 0 := by
    simp only [koszulDiff_apply, sub_zero, ContinuousAlternatingMap.curryLeft_apply_apply]
    exact (η e0).map_eq_zero_of_eq _ (by simp) Fin.zero_ne_one
  have hw0 : witnessNonTrimmedForm2 0 ![e0] = 0 := by simp [witnessNonTrimmedForm2]
  have hw1 : witnessNonTrimmedForm2 e0 ![e0] = 1 := by
    simp [witnessNonTrimmedForm2, coordOneForm2, e0]
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, hμ0, hμ1, add_zero, hw0, hw1]
    at h0 h1
  linarith

end Witnesses

end ExteriorCalculus
