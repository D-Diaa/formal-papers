module

public import PaperLib.Geometry.Manifold.JetBundle.HigherOrderFrame
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Explicit Second-Order Chain Rule on the Plane and Higher-Order Jet Witnesses

Continuation of `PaperLib.Geometry.Manifold.JetBundle.HigherOrderFrame`. This module establishes
the explicit second-order ($r = 2$) chain rule for `Manifold.higherDerivAt` of a smooth map
$\Phi : (\mathrm{Fin}\ 2 \to \mathbb{R}) \to (\mathrm{Fin}\ 2 \to \mathbb{R})$ across the standard
5-element coordinate basis $(e_y, e_z, e_{yy}, e_{yz}, e_{zz})$ of
$T_x^{(2)} (\mathrm{Fin}\ 2 \to \mathbb{R})$, together with concrete dimension and non-vanishing
witnesses demonstrating that $D_0^{(2)}(x \mapsto x^2) \ne 0$ even though
$D_0^{(1)}(x \mapsto x^2) = 0$.

## Main declarations

- `Manifold.multiIndex2Y`, `Manifold.multiIndex2Z`, `Manifold.multiIndex2YY`,
  `Manifold.multiIndex2YZ`, `Manifold.multiIndex2ZZ`: the five multi-indices of `MultiIndex 2 2`
  (with aliases noted via standard coordinate ordering `![1, 0]`, `![0, 1]`, `![2, 0]`, `![1, 1]`,
  `![0, 2]`).
- `Manifold.planePartialY`, `Manifold.planePartialZ`, `Manifold.planePartialYY`,
  `Manifold.planePartialYZ`, `Manifold.planePartialZZ`.
- `Manifold.planeBasisVec`, `Manifold.planeBasisY`, `Manifold.planeBasisZ`,
  `Manifold.planeBasisYY`, `Manifold.planeBasisYZ`, `Manifold.planeBasisZZ`.
- `Manifold.higherDerivAt_two_e_y`, `Manifold.higherDerivAt_two_e_z`,
  `Manifold.higherDerivAt_two_e_yy`, `Manifold.higherDerivAt_two_e_yz`,
  `Manifold.higherDerivAt_two_e_zz`.
- `Manifold.finrank_higherTangentSpace_real_two`, `Manifold.finrank_higherTangentSpace_fin2_two`,
  `Manifold.finrank_higherTangentSpace_euclidean2_two`,
  `Manifold.higherDerivAt_one_sq_zero`, `Manifold.higherDerivAt_two_sq_zero_ne_zero`.
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Explicit $r = 2$ chain rule on `Fin 2 → ℝ` and concrete witnesses -/

section PlaneChainRuleAndWitnesses

/-- Multi-index `![1, 0]` (`∂_y`) in `MultiIndex 2 2`. -/
@[expose] def multiIndex2Y : MultiIndex 2 2 := ⟨![1, 0], by decide⟩

/-- Multi-index `![0, 1]` (`∂_z`) in `MultiIndex 2 2`. -/
@[expose] def multiIndex2Z : MultiIndex 2 2 := ⟨![0, 1], by decide⟩

/-- Multi-index `![2, 0]` (`∂_{yy}`) in `MultiIndex 2 2`. -/
@[expose] def multiIndex2YY : MultiIndex 2 2 := ⟨![2, 0], by decide⟩

/-- Multi-index `![1, 1]` (`∂_{yz}`) in `MultiIndex 2 2`. -/
@[expose] def multiIndex2YZ : MultiIndex 2 2 := ⟨![1, 1], by decide⟩

/-- Multi-index `![0, 2]` (`∂_{zz}`) in `MultiIndex 2 2`. -/
@[expose] def multiIndex2ZZ : MultiIndex 2 2 := ⟨![0, 2], by decide⟩

private theorem sum_multiIndex_two_two {V : Type*} [AddCommMonoid V] (F : MultiIndex 2 2 → V) :
    ∑ β : MultiIndex 2 2, F β = F multiIndex2Y + F multiIndex2Z +
      F multiIndex2YY + F multiIndex2YZ + F multiIndex2ZZ := by
  have huniv : (Finset.univ : Finset (MultiIndex 2 2)) =
      {multiIndex2Y, multiIndex2Z, multiIndex2YY, multiIndex2YZ, multiIndex2ZZ} := by
    ext α; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h1 := α.2.1; have h2 := α.2.2; rw [Fin.sum_univ_two] at h1 h2
    have hc : (α 0 = 1 ∧ α 1 = 0) ∨ (α 0 = 0 ∧ α 1 = 1) ∨ (α 0 = 2 ∧ α 1 = 0) ∨
        (α 0 = 1 ∧ α 1 = 1) ∨ (α 0 = 0 ∧ α 1 = 2) := by omega
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl (MultiIndex.ext fun i ↦ by fin_cases i <;> simp [a, b, multiIndex2Y])
    · exact Or.inr (Or.inl (MultiIndex.ext fun i ↦ by fin_cases i <;> simp [a, b, multiIndex2Z]))
    · exact Or.inr (Or.inr (Or.inl
        (MultiIndex.ext fun i ↦ by fin_cases i <;> simp [a, b, multiIndex2YY])))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (MultiIndex.ext fun i ↦ by fin_cases i <;> simp [a, b, multiIndex2YZ]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (MultiIndex.ext fun i ↦ by fin_cases i <;> simp [a, b, multiIndex2ZZ]))))
  rw [huniv]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

/-- First partial derivative `∂_y g(x)` along `Pi.single 0 1` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def planePartialY (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single 0 1)

/-- First partial derivative `∂_z g(x)` along `Pi.single 1 1` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def planePartialZ (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single 1 1)

/-- Second partial derivative `∂_{yy} g(x)` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def planePartialYY (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (planePartialY g) x (Pi.single 0 1)

/-- Mixed second partial derivative `∂_{yz} g(x) = ∂_y (∂_z g)(x)` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def planePartialYZ (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (planePartialZ g) x (Pi.single 0 1)

/-- Second partial derivative `∂_{zz} g(x)` on `Fin 2 → ℝ`. -/
@[expose] noncomputable def planePartialZZ (g : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ (planePartialZ g) x (Pi.single 1 1)

/-- Standard second-order basis vector `e_α(x) ∈ T_x^{(2)} (Fin 2 → ℝ)` in global coordinates. -/
@[expose] noncomputable def planeBasisVec (x : Fin 2 → ℝ) (α : MultiIndex 2 2) :
    HigherTangentSpace 𝓘(ℝ, Fin 2 → ℝ) 2 x :=
  higherTangentBasisVec 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
    (IsManifold.chart_mem_maximalAtlas x) 2 (mem_chart_source (Fin 2 → ℝ) x) α

/-- Basis vector `e_y(x) ∈ T_x^{(2)} (Fin 2 → ℝ)`. -/
noncomputable abbrev planeBasisY (x : Fin 2 → ℝ) : HigherTangentSpace 𝓘(ℝ, Fin 2 → ℝ) 2 x :=
  planeBasisVec x multiIndex2Y

/-- Basis vector `e_z(x) ∈ T_x^{(2)} (Fin 2 → ℝ)`. -/
noncomputable abbrev planeBasisZ (x : Fin 2 → ℝ) : HigherTangentSpace 𝓘(ℝ, Fin 2 → ℝ) 2 x :=
  planeBasisVec x multiIndex2Z

/-- Basis vector `e_{yy}(x) ∈ T_x^{(2)} (Fin 2 → ℝ)`. -/
noncomputable abbrev planeBasisYY (x : Fin 2 → ℝ) : HigherTangentSpace 𝓘(ℝ, Fin 2 → ℝ) 2 x :=
  planeBasisVec x multiIndex2YY

/-- Basis vector `e_{yz}(x) ∈ T_x^{(2)} (Fin 2 → ℝ)`. -/
noncomputable abbrev planeBasisYZ (x : Fin 2 → ℝ) : HigherTangentSpace 𝓘(ℝ, Fin 2 → ℝ) 2 x :=
  planeBasisVec x multiIndex2YZ

/-- Basis vector `e_{zz}(x) ∈ T_x^{(2)} (Fin 2 → ℝ)`. -/
noncomputable abbrev planeBasisZZ (x : Fin 2 → ℝ) : HigherTangentSpace 𝓘(ℝ, Fin 2 → ℝ) 2 x :=
  planeBasisVec x multiIndex2ZZ

private theorem multiIndexDirList_plane :
    multiIndexDirList (Pi.basisFun ℝ (Fin 2)) multiIndex2Y = [Pi.single 0 1] ∧
    multiIndexDirList (Pi.basisFun ℝ (Fin 2)) multiIndex2Z = [Pi.single 1 1] ∧
    multiIndexDirList (Pi.basisFun ℝ (Fin 2)) multiIndex2YY = [Pi.single 0 1, Pi.single 0 1] ∧
    multiIndexDirList (Pi.basisFun ℝ (Fin 2)) multiIndex2YZ = [Pi.single 0 1, Pi.single 1 1] ∧
    multiIndexDirList (Pi.basisFun ℝ (Fin 2)) multiIndex2ZZ = [Pi.single 1 1, Pi.single 1 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [multiIndexDirList_def, List.finRange_succ, multiIndex2Y, multiIndex2Z, multiIndex2YY,
      multiIndex2YZ, multiIndex2ZZ, Pi.basisFun_apply]

@[simp]
theorem planeBasisVec_multiIndex2Y_covelocityMk (x : Fin 2 → ℝ)
    (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    planeBasisVec x multiIndex2Y (covelocityMk 2 f hf) = planePartialY f x := by
  simp [planeBasisVec, multiIndexDeriv_def, multiIndexDirList_plane.1, planePartialY]

@[simp]
theorem planeBasisVec_multiIndex2Z_covelocityMk (x : Fin 2 → ℝ)
    (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    planeBasisVec x multiIndex2Z (covelocityMk 2 f hf) = planePartialZ f x := by
  simp [planeBasisVec, multiIndexDeriv_def, multiIndexDirList_plane.2.1, planePartialZ]

@[simp]
theorem planeBasisVec_multiIndex2YY_covelocityMk (x : Fin 2 → ℝ)
    (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    planeBasisVec x multiIndex2YY (covelocityMk 2 f hf) = planePartialYY f x := by
  have h1d : TauCeti.iteratedFDerivAlong ℝ [Pi.single 0 1] ⇑f = planePartialY f := by
    ext w; simp [planePartialY]
  simp [planeBasisVec, multiIndexDeriv_def, multiIndexDirList_plane.2.2.1, planePartialYY, h1d]

@[simp]
theorem planeBasisVec_multiIndex2YZ_covelocityMk (x : Fin 2 → ℝ)
    (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    planeBasisVec x multiIndex2YZ (covelocityMk 2 f hf) = planePartialYZ f x := by
  have h1d : TauCeti.iteratedFDerivAlong ℝ [Pi.single 1 1] ⇑f = planePartialZ f := by
    ext w; simp [planePartialZ]
  simp [planeBasisVec, multiIndexDeriv_def, multiIndexDirList_plane.2.2.2.1, planePartialYZ, h1d]

@[simp]
theorem planeBasisVec_multiIndex2ZZ_covelocityMk (x : Fin 2 → ℝ)
    (f : C^∞⟮𝓘(ℝ, Fin 2 → ℝ), Fin 2 → ℝ; 𝓘(ℝ, ℝ), ℝ⟯) (hf : f x = 0) :
    planeBasisVec x multiIndex2ZZ (covelocityMk 2 f hf) = planePartialZZ f x := by
  have h1d : TauCeti.iteratedFDerivAlong ℝ [Pi.single 1 1] ⇑f = planePartialZ f := by
    ext w; simp [planePartialZ]
  simp [planeBasisVec, multiIndexDeriv_def, multiIndexDirList_plane.2.2.2.2, planePartialZZ, h1d]

private theorem fderiv_mul_vanish {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℝ} {x : E} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hg0 : g x = 0) (hh0 : h x = 0) (u v : E) :
    TauCeti.iteratedFDerivAlong ℝ [v] (fun w ↦ g w * h w) x = 0 ∧
    TauCeti.iteratedFDerivAlong ℝ [u, v] (fun w ↦ g w * h w) x =
      fderiv ℝ g x u * fderiv ℝ h x v + fderiv ℝ g x v * fderiv ℝ h x u := by
  have h1 : ∀ w, TauCeti.iteratedFDerivAlong ℝ [v] (fun z ↦ g z * h z) w =
      g w * TauCeti.iteratedFDerivAlong ℝ [v] h w +
        h w * TauCeti.iteratedFDerivAlong ℝ [v] g w := fun w ↦ by
    have hd : HasFDerivAt (fun z ↦ g z * h z) (g w • fderiv ℝ h w + h w • fderiv ℝ g w) w :=
      (hg.differentiable (by simp) w).hasFDerivAt.mul (hh.differentiable (by simp) w).hasFDerivAt
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil, hd.fderiv]
    simp [smul_eq_mul]
  refine ⟨by rw [h1 x, hg0, hh0]; ring, ?_⟩
  rw [TauCeti.iteratedFDerivAlong_cons_apply, funext h1]
  have hlen1 : (1 : ℕ∞ω) + [v].length ≤ ∞ := by simp
  have hd_hv : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ [v] h) x :=
    (hh.iteratedFDerivAlong [v] hlen1).differentiable one_ne_zero x
  have hd_gv : DifferentiableAt ℝ (TauCeti.iteratedFDerivAlong ℝ [v] g) x :=
    (hg.iteratedFDerivAlong [v] hlen1).differentiable one_ne_zero x
  have hd_sum : HasFDerivAt
      (fun w ↦ g w * TauCeti.iteratedFDerivAlong ℝ [v] h w +
        h w * TauCeti.iteratedFDerivAlong ℝ [v] g w)
      ((g x • fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ [v] h) x +
          TauCeti.iteratedFDerivAlong ℝ [v] h x • fderiv ℝ g x) +
        (h x • fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ [v] g) x +
          TauCeti.iteratedFDerivAlong ℝ [v] g x • fderiv ℝ h x)) x :=
    ((hg.differentiable (by simp) x).hasFDerivAt.mul hd_hv.hasFDerivAt).add
      ((hh.differentiable (by simp) x).hasFDerivAt.mul hd_gv.hasFDerivAt)
  rw [hd_sum.fderiv]
  simp only [add_apply, smul_apply, hg0, hh0, zero_smul, zero_add, smul_eq_mul,
    TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_nil]
  ring

private theorem higherDerivBasisMatrix_plane (Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ)
    (β α : MultiIndex 2 2) :
    higherDerivBasisMatrix 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
      (Pi.basisFun ℝ (Fin 2)) (chartAt _ x) (chartAt _ (Φ x)) 2 Φ x β α =
      TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList (Pi.basisFun ℝ (Fin 2)) α)
        (fun z ↦ (((Nat.factorial (β 0) : ℝ))⁻¹ * ((Nat.factorial (β 1) : ℝ))⁻¹) *
          ((Φ z 0 - Φ x 0) ^ (β 0) * (Φ z 1 - Φ x 1) ^ (β 1))) x := by
  have hcoord : ∀ (j : Fin 2) (w : Fin 2 → ℝ), (Pi.basisFun ℝ (Fin 2)).coord j w = w j :=
    fun j w ↦ by simp [Module.Basis.coord_apply, Pi.basisFun_repr]
  have hext₁ : ∀ p z : Fin 2 → ℝ, (chartAt (Fin 2 → ℝ) p).extend 𝓘(ℝ, Fin 2 → ℝ) z = z :=
    fun p z ↦ by simp
  have hext₂ : ∀ p z : Fin 2 → ℝ, ((chartAt (Fin 2 → ℝ) p).extend 𝓘(ℝ, Fin 2 → ℝ)).symm z = z :=
    fun p z ↦ by simp
  simp only [higherDerivBasisMatrix_def, Fin.prod_univ_two, hcoord, hext₁, hext₂,
    multiIndexDeriv_def]

private theorem planeHigherDerivAt_eq {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ) (x : Fin 2 → ℝ) (α : MultiIndex 2 2) :
    higherDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 x Φ hΦ (planeBasisVec x α) =
      TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList (Pi.basisFun ℝ (Fin 2)) α)
          (fun z ↦ Φ z 0) x • planeBasisY (Φ x) +
      TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList (Pi.basisFun ℝ (Fin 2)) α)
          (fun z ↦ Φ z 1) x • planeBasisZ (Φ x) +
      ((2⁻¹ : ℝ) * TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList (Pi.basisFun ℝ (Fin 2)) α)
          (fun z ↦ (Φ z 0 - Φ x 0) * (Φ z 0 - Φ x 0)) x) • planeBasisYY (Φ x) +
      TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList (Pi.basisFun ℝ (Fin 2)) α)
          (fun z ↦ (Φ z 0 - Φ x 0) * (Φ z 1 - Φ x 1)) x • planeBasisYZ (Φ x) +
      ((2⁻¹ : ℝ) * TauCeti.iteratedFDerivAlong ℝ (multiIndexDirList (Pi.basisFun ℝ (Fin 2)) α)
          (fun z ↦ (Φ z 1 - Φ x 1) * (Φ z 1 - Φ x 1)) x) • planeBasisZZ (Φ x) := by
  set dirs := multiIndexDirList (Pi.basisFun ℝ (Fin 2)) α
  rw [planeBasisVec, higherDerivAt_higherTangentBasisVec _ _
    (IsManifold.chart_mem_maximalAtlas x) (IsManifold.chart_mem_maximalAtlas (Φ x)) 2 hΦ
    (mem_chart_source _ x) (mem_chart_source _ (Φ x)), sum_multiIndex_two_two]
  change _ • planeBasisY (Φ x) + _ • planeBasisZ (Φ x) + _ • planeBasisYY (Φ x) +
    _ • planeBasisYZ (Φ x) + _ • planeBasisZZ (Φ x) = _
  have hΦ0 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp hΦ.contDiff
  have hΦ1 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp hΦ.contDiff
  have hlen : (dirs.length : ℕ∞ω) ≤ ∞ := (ENat.natCast_lt_of_coe_top_le_withTop le_rfl _).le
  have hne : dirs ≠ [] := List.ne_nil_of_length_pos (by
    simpa [dirs] using Nat.pos_of_ne_zero (Nat.ne_of_gt α.one_le_sum))
  have hsub : ∀ (g : (Fin 2 → ℝ) → ℝ), ContDiff ℝ ∞ g → ∀ c : ℝ,
      TauCeti.iteratedFDerivAlong ℝ dirs (fun z ↦ g z - c) x =
        TauCeti.iteratedFDerivAlong ℝ dirs g x := fun g hg c ↦ by
    rw [show (fun z ↦ g z - c) = g - fun _ ↦ c from rfl,
      TauCeti.iteratedFDerivAlong_sub hg contDiff_const dirs hlen]
    rcases List.exists_cons_of_ne_nil hne with ⟨v, ws, hdirs⟩
    simp [hdirs]
  have hm_y : higherDerivBasisMatrix 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
      (Pi.basisFun ℝ (Fin 2)) (chartAt _ x) (chartAt _ (Φ x)) 2 Φ x multiIndex2Y α =
      TauCeti.iteratedFDerivAlong ℝ dirs (fun z ↦ Φ z 0) x := by
    rw [higherDerivBasisMatrix_plane]; simp only [multiIndex2Y, MultiIndex.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial_one, Nat.cast_one, inv_one,
      Nat.factorial_zero, mul_one, pow_one, pow_zero, one_mul]
    exact hsub _ hΦ0 (Φ x 0)
  have hm_z : higherDerivBasisMatrix 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
      (Pi.basisFun ℝ (Fin 2)) (chartAt _ x) (chartAt _ (Φ x)) 2 Φ x multiIndex2Z α =
      TauCeti.iteratedFDerivAlong ℝ dirs (fun z ↦ Φ z 1) x := by
    rw [higherDerivBasisMatrix_plane]; simp only [multiIndex2Z, MultiIndex.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      Nat.factorial_one, mul_one, pow_zero, pow_one, one_mul]
    exact hsub _ hΦ1 (Φ x 1)
  have hm_yy : higherDerivBasisMatrix 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
      (Pi.basisFun ℝ (Fin 2)) (chartAt _ x) (chartAt _ (Φ x)) 2 Φ x multiIndex2YY α =
      (2⁻¹ : ℝ) * TauCeti.iteratedFDerivAlong ℝ dirs
        (fun z ↦ (Φ z 0 - Φ x 0) * (Φ z 0 - Φ x 0)) x := by
    rw [higherDerivBasisMatrix_plane]
    have hf : (fun z ↦ (((Nat.factorial (multiIndex2YY 0) : ℝ))⁻¹ *
        ((Nat.factorial (multiIndex2YY 1) : ℝ))⁻¹) *
        ((Φ z 0 - Φ x 0) ^ (multiIndex2YY 0) * (Φ z 1 - Φ x 1) ^ (multiIndex2YY 1))) =
        (2⁻¹ : ℝ) • fun z ↦ (Φ z 0 - Φ x 0) * (Φ z 0 - Φ x 0) := by
      ext z; simp [multiIndex2YY, pow_two]
    rw [hf, TauCeti.iteratedFDerivAlong_const_smul
      ((hΦ0.sub contDiff_const).mul (hΦ0.sub contDiff_const)) (2⁻¹ : ℝ) dirs hlen]; rfl
  have hm_yz : higherDerivBasisMatrix 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
      (Pi.basisFun ℝ (Fin 2)) (chartAt _ x) (chartAt _ (Φ x)) 2 Φ x multiIndex2YZ α =
      TauCeti.iteratedFDerivAlong ℝ dirs (fun z ↦ (Φ z 0 - Φ x 0) * (Φ z 1 - Φ x 1)) x := by
    rw [higherDerivBasisMatrix_plane]; simp [multiIndex2YZ, dirs]
  have hm_zz : higherDerivBasisMatrix 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) (Pi.basisFun ℝ (Fin 2))
      (Pi.basisFun ℝ (Fin 2)) (chartAt _ x) (chartAt _ (Φ x)) 2 Φ x multiIndex2ZZ α =
      (2⁻¹ : ℝ) * TauCeti.iteratedFDerivAlong ℝ dirs
        (fun z ↦ (Φ z 1 - Φ x 1) * (Φ z 1 - Φ x 1)) x := by
    rw [higherDerivBasisMatrix_plane]
    have hf : (fun z ↦ (((Nat.factorial (multiIndex2ZZ 0) : ℝ))⁻¹ *
        ((Nat.factorial (multiIndex2ZZ 1) : ℝ))⁻¹) *
        ((Φ z 0 - Φ x 0) ^ (multiIndex2ZZ 0) * (Φ z 1 - Φ x 1) ^ (multiIndex2ZZ 1))) =
        (2⁻¹ : ℝ) • fun z ↦ (Φ z 1 - Φ x 1) * (Φ z 1 - Φ x 1) := by
      ext z; simp [multiIndex2ZZ, pow_two]
    rw [hf, TauCeti.iteratedFDerivAlong_const_smul
      ((hΦ1.sub contDiff_const).mul (hΦ1.sub contDiff_const)) (2⁻¹ : ℝ) dirs hlen]; rfl
  rw [hm_y, hm_z, hm_yy, hm_yz, hm_zz]

private theorem fderiv_sub_const_dir {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (x v : Fin 2 → ℝ) :
    fderiv ℝ (fun w ↦ g w - c) x v = fderiv ℝ g x v := by
  have hd : HasFDerivAt (fun w ↦ g w - c) (fderiv ℝ g x - 0) x :=
    (hg.differentiable (by simp) x).hasFDerivAt.sub (hasFDerivAt_const (𝕜 := ℝ) c x)
  rw [sub_zero] at hd; rw [hd.fderiv]

private theorem planeSecondOrder_eval {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ) (x u v : Fin 2 → ℝ) :
    ((2⁻¹ : ℝ) * TauCeti.iteratedFDerivAlong ℝ [u, v]
        (fun z ↦ (Φ z 0 - Φ x 0) * (Φ z 0 - Φ x 0)) x) =
        fderiv ℝ (fun w ↦ Φ w 0) x u * fderiv ℝ (fun w ↦ Φ w 0) x v ∧
      TauCeti.iteratedFDerivAlong ℝ [u, v]
        (fun z ↦ (Φ z 0 - Φ x 0) * (Φ z 1 - Φ x 1)) x =
        fderiv ℝ (fun w ↦ Φ w 0) x u * fderiv ℝ (fun w ↦ Φ w 1) x v +
          fderiv ℝ (fun w ↦ Φ w 0) x v * fderiv ℝ (fun w ↦ Φ w 1) x u ∧
      ((2⁻¹ : ℝ) * TauCeti.iteratedFDerivAlong ℝ [u, v]
        (fun z ↦ (Φ z 1 - Φ x 1) * (Φ z 1 - Φ x 1)) x) =
        fderiv ℝ (fun w ↦ Φ w 1) x u * fderiv ℝ (fun w ↦ Φ w 1) x v := by
  have hΦ0 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp hΦ.contDiff
  have hΦ1 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp hΦ.contDiff
  rw [(fderiv_mul_vanish (hΦ0.sub contDiff_const) (hΦ0.sub contDiff_const)
      (sub_self _) (sub_self _) u v).2,
    (fderiv_mul_vanish (hΦ0.sub contDiff_const) (hΦ1.sub contDiff_const)
      (sub_self _) (sub_self _) u v).2,
    (fderiv_mul_vanish (hΦ1.sub contDiff_const) (hΦ1.sub contDiff_const)
      (sub_self _) (sub_self _) u v).2]
  simp only [fderiv_sub_const_dir hΦ0, fderiv_sub_const_dir hΦ1]
  exact ⟨by ring, trivial, by ring⟩

/-- Explicit $r = 2$ chain rule on `Fin 2 → ℝ` for `e_y`. -/
theorem higherDerivAt_two_e_y {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ) (x : Fin 2 → ℝ) :
    higherDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 x Φ hΦ (planeBasisY x) =
      planePartialY (fun w ↦ Φ w 0) x • planeBasisY (Φ x) +
      planePartialY (fun w ↦ Φ w 1) x • planeBasisZ (Φ x) := by
  rw [planeBasisY, planeHigherDerivAt_eq hΦ x multiIndex2Y, multiIndexDirList_plane.1]
  have hΦ0 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp hΦ.contDiff
  have hΦ1 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp hΦ.contDiff
  have hv00 := (fderiv_mul_vanish (hΦ0.sub contDiff_const) (hΦ0.sub contDiff_const)
    (sub_self (Φ x 0)) (sub_self (Φ x 0)) (Pi.single 0 1) (Pi.single 0 1)).1
  have hv01 := (fderiv_mul_vanish (hΦ0.sub contDiff_const) (hΦ1.sub contDiff_const)
    (sub_self (Φ x 0)) (sub_self (Φ x 1)) (Pi.single 0 1) (Pi.single 0 1)).1
  have hv11 := (fderiv_mul_vanish (hΦ1.sub contDiff_const) (hΦ1.sub contDiff_const)
    (sub_self (Φ x 1)) (sub_self (Φ x 1)) (Pi.single 0 1) (Pi.single 0 1)).1
  rw [hv00, hv01, hv11]
  simp [planePartialY]

/-- Explicit $r = 2$ chain rule on `Fin 2 → ℝ` for `e_z`. -/
theorem higherDerivAt_two_e_z {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ) (x : Fin 2 → ℝ) :
    higherDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 x Φ hΦ (planeBasisZ x) =
      planePartialZ (fun w ↦ Φ w 0) x • planeBasisY (Φ x) +
      planePartialZ (fun w ↦ Φ w 1) x • planeBasisZ (Φ x) := by
  rw [planeBasisZ, planeHigherDerivAt_eq hΦ x multiIndex2Z, multiIndexDirList_plane.2.1]
  have hΦ0 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 0) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp hΦ.contDiff
  have hΦ1 : ContDiff ℝ ∞ (fun w : Fin 2 → ℝ ↦ Φ w 1) :=
    (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp hΦ.contDiff
  have hv00 := (fderiv_mul_vanish (hΦ0.sub contDiff_const) (hΦ0.sub contDiff_const)
    (sub_self (Φ x 0)) (sub_self (Φ x 0)) (Pi.single 1 1) (Pi.single 1 1)).1
  have hv01 := (fderiv_mul_vanish (hΦ0.sub contDiff_const) (hΦ1.sub contDiff_const)
    (sub_self (Φ x 0)) (sub_self (Φ x 1)) (Pi.single 1 1) (Pi.single 1 1)).1
  have hv11 := (fderiv_mul_vanish (hΦ1.sub contDiff_const) (hΦ1.sub contDiff_const)
    (sub_self (Φ x 1)) (sub_self (Φ x 1)) (Pi.single 1 1) (Pi.single 1 1)).1
  rw [hv00, hv01, hv11]
  simp [planePartialZ]

/-- Explicit $r = 2$ chain rule on `Fin 2 → ℝ` for `e_{yy}`. -/
theorem higherDerivAt_two_e_yy {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ) (x : Fin 2 → ℝ) :
    higherDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 x Φ hΦ (planeBasisYY x) =
      planePartialYY (fun w ↦ Φ w 0) x • planeBasisY (Φ x) +
      planePartialYY (fun w ↦ Φ w 1) x • planeBasisZ (Φ x) +
      (planePartialY (fun w ↦ Φ w 0) x ^ 2) • planeBasisYY (Φ x) +
      (2 * planePartialY (fun w ↦ Φ w 0) x * planePartialY (fun w ↦ Φ w 1) x) •
        planeBasisYZ (Φ x) +
      (planePartialY (fun w ↦ Φ w 1) x ^ 2) • planeBasisZZ (Φ x) := by
  rw [planeBasisYY, planeHigherDerivAt_eq hΦ x multiIndex2YY, multiIndexDirList_plane.2.2.1]
  obtain ⟨h1, h2, h3⟩ := planeSecondOrder_eval hΦ x (Pi.single 0 1) (Pi.single 0 1)
  rw [h1, h2, h3]
  have h1d : ∀ g : (Fin 2 → ℝ) → ℝ,
      TauCeti.iteratedFDerivAlong ℝ [Pi.single 0 1] g = planePartialY g := fun g ↦ by
    ext w; simp [planePartialY]
  simp only [TauCeti.iteratedFDerivAlong_cons_apply, h1d, planePartialYY, planePartialY,
    ← pow_two, ← two_mul, ← mul_assoc]

/-- Explicit $r = 2$ chain rule on `Fin 2 → ℝ` for `e_{yz}`. -/
theorem higherDerivAt_two_e_yz {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ) (x : Fin 2 → ℝ) :
    higherDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 x Φ hΦ (planeBasisYZ x) =
      planePartialYZ (fun w ↦ Φ w 0) x • planeBasisY (Φ x) +
      planePartialYZ (fun w ↦ Φ w 1) x • planeBasisZ (Φ x) +
      (planePartialY (fun w ↦ Φ w 0) x * planePartialZ (fun w ↦ Φ w 0) x) •
        planeBasisYY (Φ x) +
      (planePartialY (fun w ↦ Φ w 0) x * planePartialZ (fun w ↦ Φ w 1) x +
        planePartialZ (fun w ↦ Φ w 0) x * planePartialY (fun w ↦ Φ w 1) x) •
        planeBasisYZ (Φ x) +
      (planePartialY (fun w ↦ Φ w 1) x * planePartialZ (fun w ↦ Φ w 1) x) •
        planeBasisZZ (Φ x) := by
  rw [planeBasisYZ, planeHigherDerivAt_eq hΦ x multiIndex2YZ, multiIndexDirList_plane.2.2.2.1]
  obtain ⟨h1, h2, h3⟩ := planeSecondOrder_eval hΦ x (Pi.single 0 1) (Pi.single 1 1)
  rw [h1, h2, h3]
  have h1d : ∀ g : (Fin 2 → ℝ) → ℝ,
      TauCeti.iteratedFDerivAlong ℝ [Pi.single 1 1] g = planePartialZ g := fun g ↦ by
    ext w; simp [planePartialZ]
  simp only [TauCeti.iteratedFDerivAlong_cons_apply, h1d, planePartialYZ, planePartialY,
    planePartialZ]

/-- Explicit $r = 2$ chain rule on `Fin 2 → ℝ` for `e_{zz}`. -/
theorem higherDerivAt_two_e_zz {Φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (hΦ : ContMDiff 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) ∞ Φ) (x : Fin 2 → ℝ) :
    higherDerivAt 𝓘(ℝ, Fin 2 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) 2 x Φ hΦ (planeBasisZZ x) =
      planePartialZZ (fun w ↦ Φ w 0) x • planeBasisY (Φ x) +
      planePartialZZ (fun w ↦ Φ w 1) x • planeBasisZ (Φ x) +
      (planePartialZ (fun w ↦ Φ w 0) x ^ 2) • planeBasisYY (Φ x) +
      (2 * planePartialZ (fun w ↦ Φ w 0) x * planePartialZ (fun w ↦ Φ w 1) x) •
        planeBasisYZ (Φ x) +
      (planePartialZ (fun w ↦ Φ w 1) x ^ 2) • planeBasisZZ (Φ x) := by
  rw [planeBasisZZ, planeHigherDerivAt_eq hΦ x multiIndex2ZZ, multiIndexDirList_plane.2.2.2.2]
  obtain ⟨h1, h2, h3⟩ := planeSecondOrder_eval hΦ x (Pi.single 1 1) (Pi.single 1 1)
  rw [h1, h2, h3]
  have h1d : ∀ g : (Fin 2 → ℝ) → ℝ,
      TauCeti.iteratedFDerivAlong ℝ [Pi.single 1 1] g = planePartialZ g := fun g ↦ by
    ext w; simp [planePartialZ]
  simp only [TauCeti.iteratedFDerivAlong_cons_apply, h1d, planePartialZZ, planePartialZ,
    ← pow_two, ← two_mul, ← mul_assoc]

/-- Concrete witness ($n = 1, r = 2$): $\dim_{\mathbb{R}} T_0^{(2)} \mathbb{R} = 2$. -/
theorem finrank_higherTangentSpace_real_two :
    Module.finrank ℝ (HigherTangentSpace 𝓘(ℝ, ℝ) 2 (0 : ℝ)) = 2 := by
  rw [finrank_higherTangentSpace_eq_choose]; simp

/-- Concrete witness ($n = 2, r = 2$ on `Fin 2 → ℝ`):
$\dim_{\mathbb{R}} T_0^{(2)} (\mathrm{Fin}\ 2 \to \mathbb{R}) = 5$. -/
theorem finrank_higherTangentSpace_fin2_two :
    Module.finrank ℝ (HigherTangentSpace 𝓘(ℝ, Fin 2 → ℝ) 2 (0 : Fin 2 → ℝ)) = 5 := by
  rw [finrank_higherTangentSpace_eq_choose, Module.finrank_fin_fun]; decide

/-- Concrete witness ($n = 2, r = 2$ on `EuclideanSpace ℝ (Fin 2)`):
$\dim_{\mathbb{R}} T_0^{(2)} \mathbb{R}^2 = 5$. -/
theorem finrank_higherTangentSpace_euclidean2_two :
    Module.finrank ℝ
      (HigherTangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 2 (0 : EuclideanSpace ℝ (Fin 2))) = 5 := by
  rw [finrank_higherTangentSpace_eq_choose, finrank_euclideanSpace_fin]; decide

/-- Concrete witness: the squaring map `x ↦ x ^ 2` on `ℝ` has vanishing first-order derivative
`D_0^{(1)} (x ↦ x ^ 2) = 0` at `0`. -/
theorem higherDerivAt_one_sq_zero :
    higherDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (0 : ℝ) (fun x : ℝ ↦ x ^ 2) (contMDiff_id.pow 2) = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  apply (higherTangentOneEquiv 𝓘(ℝ, ℝ) ((0 : ℝ) ^ 2)).injective
  rw [higherTangentOneEquiv_naturality (φ := fun x : ℝ ↦ x ^ 2) (contMDiff_id.pow 2) v,
    LinearMap.zero_apply, map_zero]
  have hd : HasFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : ℝ →L[ℝ] ℝ) 0 := by
    have hmul : HasFDerivAt (fun x : ℝ ↦ id x * id x)
        ((0 : ℝ) • ContinuousLinearMap.id ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.id ℝ ℝ) 0 :=
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).mul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))
    have hfn : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ id x * id x := funext fun x ↦ pow_two x
    rw [hfn]
    simpa using hmul
  rw [mfderiv_eq_fderiv, hd.fderiv]
  simp

/-- Concrete witness: although `D_0^{(1)} (x ↦ x ^ 2) = 0`, the second-order derivative
`D_0^{(2)} (x ↦ x ^ 2)` at `0` is non-zero (`≠ 0`). -/
theorem higherDerivAt_two_sq_zero_ne_zero :
    higherDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (0 : ℝ) (fun x : ℝ ↦ x ^ 2) (contMDiff_id.pow 2) ≠ 0 := by
  intro hzero
  let α₂ : MultiIndex 1 2 := ⟨![2], by decide⟩
  let e₂ : HigherTangentSpace 𝓘(ℝ, ℝ) 2 (0 : ℝ) :=
    higherTangentBasisVec 𝓘(ℝ, ℝ) (Module.Basis.singleton (Fin 1) ℝ)
      (IsManifold.chart_mem_maximalAtlas (0 : ℝ)) 2 (mem_chart_source ℝ (0 : ℝ)) α₂
  let idMap : C^∞⟮𝓘(ℝ, ℝ), ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨id, contMDiff_id⟩
  have hid0 : idMap ((0 : ℝ) ^ 2) = 0 := by change id ((0 : ℝ) ^ 2) = 0; norm_num
  have heval : higherDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 2 (0 : ℝ) (fun x : ℝ ↦ x ^ 2)
      (contMDiff_id.pow 2) e₂ (covelocityMk 2 idMap hid0) = 0 := by rw [hzero]; rfl
  rw [higherDerivAt_apply, covelocityPullback_covelocityMk] at heval
  have hcomp0 : (idMap.comp (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun x : ℝ ↦ x ^ 2) (contMDiff_id.pow 2))) 0 = 0 := by
    change id ((0 : ℝ) ^ 2) = 0; norm_num
  have hval : e₂ (covelocityMk 2 (idMap.comp (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun x : ℝ ↦ x ^ 2) (contMDiff_id.pow 2))) hcomp0) = 2 := by
    rw [higherTangentBasisVec_apply_covelocityMk]
    have hdir : multiIndexDirList (Module.Basis.singleton (Fin 1) ℝ) α₂ = [(1 : ℝ), (1 : ℝ)] := by
      simp [multiIndexDirList_def, List.finRange_succ, α₂]
    have hfn : (⇑(idMap.comp (contMDiffMapMk 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x : ℝ ↦ x ^ 2)
        (contMDiff_id.pow 2))) ∘ ((chartAt ℝ (0 : ℝ)).extend 𝓘(ℝ, ℝ)).symm) =
        fun w : ℝ ↦ id w * id w := by
      ext w; change id (w ^ 2) = id w * id w; simp [pow_two]
    have hx0 : (chartAt ℝ (0 : ℝ)).extend 𝓘(ℝ, ℝ) 0 = 0 := by simp
    rw [multiIndexDeriv_def, hdir, hfn, hx0,
      (fderiv_mul_vanish contDiff_id contDiff_id rfl rfl (1 : ℝ) (1 : ℝ)).2]
    simp; norm_num
  linarith

end PlaneChainRuleAndWitnesses

end Manifold
