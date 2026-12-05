module

public import PaperLib.Analysis.VonNeumannAlgebra.MatrixAmplification
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.SetTheory.Cardinal.NatCard

/-!
# $\ell^\infty$-Direct Sums and Bounded-Dimension Matrix Decompositions

This module develops arbitrary-index $\ell^\infty$-direct sums
$\bigoplus_{\alpha \in \Gamma}^{\ell^\infty} M_\alpha$ on $\ell^2(\Gamma, H_\alpha)$ over
$\mathbb{C}$ under standard Lean axioms.

## Main declarations

- `VonNeumannAlgebra.piInftyVNAIncl`, `VonNeumannAlgebra.piInftyVNACoord`,
  `VonNeumannAlgebra.piInftyVNAEntry`: coordinate inclusions, projections, and block entries.
- `VonNeumannAlgebra.piInftyVNA`, `VonNeumannAlgebra.mem_piInftyVNA_iff`,
  `VonNeumannAlgebra.piInftyVNADiag`, `VonNeumannAlgebra.piInftyVNAFinStarAlgEquiv`:
  $\ell^\infty$-direct sum von Neumann algebra, diagonal assembly, and finite-product equivalence.
- `VonNeumannAlgebra.isMulComm_piInftyVNA`, `VonNeumannAlgebra.isTypeI_piInftyVNA`: preservation
  of commutativity and Murray–von Neumann Type I under $\ell^\infty$-direct sums.
- `VonNeumannAlgebra.boundedDimUnitaryEquiv`,
  `VonNeumannAlgebra.piInftyIndexedMatrixVNABoundedDimStarAlgEquiv`: grouping a bounded-dimension
  family of matrix amplifications by fiber cardinality.

## Source correspondence

- J. Dixmier, *Von Neumann Algebras*, North-Holland, 1981, Part I, Ch. 1–2.
- M. Takesaki, *Theory of Operator Algebras I*, Springer, 1979, Ch. IV–V.
-/

public section

open scoped ENNReal InnerProductSpace

namespace VonNeumannAlgebra

section PiInftyCoordinates

variable {Γ : Type*} {H : Γ → Type*}
  [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℂ (H α)]

/-- The `α`-th isometric coordinate inclusion $H_\alpha \hookrightarrow \ell^2(\Gamma, H)$. -/
@[expose] noncomputable def piInftyVNAIncl (α : Γ) : H α →L[ℂ] lp H 2 :=
  let _ := Classical.decEq Γ; lp.singleContinuousLinearMap ℂ H 2 α

theorem piInftyVNAIncl_def (α : Γ) :
    piInftyVNAIncl (H := H) α = let _ := Classical.decEq Γ; lp.singleContinuousLinearMap ℂ H 2 α :=
  rfl

@[simp] theorem piInftyVNAIncl_apply (α : Γ) (x : H α) :
    piInftyVNAIncl α x = let _ := Classical.decEq Γ; lp.single 2 α x := rfl

/-- Each coordinate inclusion `piInftyVNAIncl α` is an isometry. -/
theorem isometry_piInftyVNAIncl (α : Γ) : Isometry (piInftyVNAIncl (H := H) α) :=
  let _ := Classical.decEq Γ; lp.isometry_single (E := H) (p := 2) α

/-- Each coordinate inclusion preserves vector norms. -/
theorem norm_piInftyVNAIncl_apply (α : Γ) (x : H α) : ‖piInftyVNAIncl α x‖ = ‖x‖ :=
  let _ := Classical.decEq Γ; lp.norm_single (E := H) (p := 2) (by norm_num) α x

/-- Each coordinate inclusion has operator norm at most `1`. -/
theorem norm_piInftyVNAIncl_le (α : Γ) : ‖piInftyVNAIncl (H := H) α‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ ↦ by
    rw [one_mul, norm_piInftyVNAIncl_apply]

/-- Inner product of a coordinate-included vector with a vector in $\ell^2(\Gamma, H)$. -/
theorem inner_piInftyVNAIncl_left (α : Γ) (x : H α) (ξ : lp H 2) :
    ⟪piInftyVNAIncl α x, ξ⟫_ℂ = ⟪x, ξ α⟫_ℂ :=
  let _ := Classical.decEq Γ; lp.inner_single_left (𝕜 := ℂ) α x ξ

/-- Inner product of a vector in $\ell^2(\Gamma, H)$ with a coordinate-included vector. -/
theorem inner_piInftyVNAIncl_right (α : Γ) (x : H α) (ξ : lp H 2) :
    ⟪ξ, piInftyVNAIncl α x⟫_ℂ = ⟪ξ α, x⟫_ℂ :=
  let _ := Classical.decEq Γ; lp.inner_single_right (𝕜 := ℂ) α x ξ

/-- Every vector in $\ell^2(\Gamma, H)$ is the unconditionally convergent sum of its coordinate
embeddings. -/
theorem hasSum_piInftyVNAIncl (ξ : lp H 2) : HasSum (fun α : Γ ↦ piInftyVNAIncl α (ξ α)) ξ :=
  let _ := Classical.decEq Γ; lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ

/-- The `α`-th coordinate projection $\ell^2(\Gamma, H) \to H_\alpha$. -/
@[expose] noncomputable def piInftyVNACoord (α : Γ) : lp H 2 →L[ℂ] H α := lp.evalCLM ℂ H 2 α

theorem piInftyVNACoord_def (α : Γ) : piInftyVNACoord (H := H) α = lp.evalCLM ℂ H 2 α := rfl

@[simp] theorem piInftyVNACoord_apply (α : Γ) (ξ : lp H 2) : piInftyVNACoord α ξ = ξ α := rfl

/-- Each coordinate projection has operator norm at most `1`. -/
theorem norm_piInftyVNACoord_le (α : Γ) : ‖piInftyVNACoord (H := H) α‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    simpa only [piInftyVNACoord_apply, one_mul] using
      lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) ξ α

/-- Coordinate evaluation of a coordinate-included vector vanishes off the diagonal. -/
theorem piInftyVNACoord_piInftyVNAIncl_of_ne {α β : Γ} (hαβ : α ≠ β) (x : H β) :
    piInftyVNACoord α (piInftyVNAIncl β x) = 0 := by
  let _ := Classical.decEq Γ; simp [piInftyVNAIncl_apply, hαβ]

/-- Coordinate evaluation of a coordinate-included vector on the diagonal. -/
theorem piInftyVNACoord_piInftyVNAIncl_self (α : Γ) (x : H α) :
    piInftyVNACoord α (piInftyVNAIncl α x) = x := by
  let _ := Classical.decEq Γ; simp [piInftyVNAIncl_apply]

private lemma inner_piInftyVNAIncl_incl_of_ne {α β : Γ} (hαβ : α ≠ β) (x : H α) (y : H β) :
    ⟪piInftyVNAIncl α x, piInftyVNAIncl β y⟫_ℂ = 0 := by
  rw [inner_piInftyVNAIncl_left, ← piInftyVNACoord_apply,
    piInftyVNACoord_piInftyVNAIncl_of_ne hαβ, inner_zero_right]

private lemma inner_piInftyVNAIncl_incl_self (α : Γ) (x y : H α) :
    ⟪piInftyVNAIncl α x, piInftyVNAIncl α y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [inner_piInftyVNAIncl_left, ← piInftyVNACoord_apply, piInftyVNACoord_piInftyVNAIncl_self]

@[simp] theorem piInftyVNACoord_comp_piInftyVNAIncl_self (α : Γ) :
    piInftyVNACoord (H := H) α ∘L piInftyVNAIncl α = 1 := by
  ext x; exact piInftyVNACoord_piInftyVNAIncl_self α x

/-- Composition of a coordinate projection with a coordinate inclusion at distinct indices. -/
theorem piInftyVNACoord_comp_piInftyVNAIncl_of_ne {α β : Γ} (hαβ : α ≠ β) :
    piInftyVNACoord (H := H) α ∘L piInftyVNAIncl β = 0 := by
  ext x; exact piInftyVNACoord_piInftyVNAIncl_of_ne hαβ x

variable [∀ α, CompleteSpace (H α)]
@[simp] theorem adjoint_piInftyVNAIncl (α : Γ) :
    (piInftyVNAIncl (H := H) α).adjoint = piInftyVNACoord α := by
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ξ x
  rw [piInftyVNACoord_apply, inner_piInftyVNAIncl_right]

@[simp] theorem adjoint_piInftyVNACoord (α : Γ) :
    (piInftyVNACoord (H := H) α).adjoint = piInftyVNAIncl α := by
  rw [← adjoint_piInftyVNAIncl, ContinuousLinearMap.adjoint_adjoint]
end PiInftyCoordinates

section PiInftyEntries

variable {Γ : Type*} {H : Γ → Type*}
  [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℂ (H α)]

/-- The `(α, β)` block entry $P_\alpha T \iota_\beta \in \mathcal{B}(H_\beta, H_\alpha)$ of a
bounded operator `T : lp H 2 →L[ℂ] lp H 2`. -/
@[expose] noncomputable def piInftyVNAEntry (T : lp H 2 →L[ℂ] lp H 2) (α β : Γ) :
    H β →L[ℂ] H α := piInftyVNACoord α ∘L T ∘L piInftyVNAIncl β

theorem piInftyVNAEntry_def (T : lp H 2 →L[ℂ] lp H 2) (α β : Γ) :
    piInftyVNAEntry T α β = piInftyVNACoord α ∘L T ∘L piInftyVNAIncl β := rfl

@[simp] theorem piInftyVNAEntry_apply (T : lp H 2 →L[ℂ] lp H 2) (α β : Γ) (x : H β) :
    piInftyVNAEntry T α β x = T (piInftyVNAIncl β x) α := rfl

@[simp] theorem piInftyVNAEntry_zero (α β : Γ) :
    piInftyVNAEntry (0 : lp H 2 →L[ℂ] lp H 2) α β = 0 := by ext x; simp

@[simp] theorem piInftyVNAEntry_one_self (α : Γ) :
    piInftyVNAEntry (1 : lp H 2 →L[ℂ] lp H 2) α α = 1 := by ext x; simp

/-- Off-diagonal `(α, β)` block entries of the identity operator vanish. -/
theorem piInftyVNAEntry_one_of_ne {α β : Γ} (hαβ : α ≠ β) :
    piInftyVNAEntry (1 : lp H 2 →L[ℂ] lp H 2) α β = 0 := by
  ext x; exact piInftyVNACoord_piInftyVNAIncl_of_ne hαβ x

@[simp] theorem piInftyVNAEntry_add (A B : lp H 2 →L[ℂ] lp H 2) (α β : Γ) :
    piInftyVNAEntry (A + B) α β = piInftyVNAEntry A α β + piInftyVNAEntry B α β := by ext x; simp

@[simp] theorem piInftyVNAEntry_sub (A B : lp H 2 →L[ℂ] lp H 2) (α β : Γ) :
    piInftyVNAEntry (A - B) α β = piInftyVNAEntry A α β - piInftyVNAEntry B α β := by ext x; simp

@[simp] theorem piInftyVNAEntry_smul (c : ℂ) (A : lp H 2 →L[ℂ] lp H 2) (α β : Γ) :
    piInftyVNAEntry (c • A) α β = c • piInftyVNAEntry A α β := by ext x; simp

/-- Every block entry has operator norm bounded by the operator norm of `T`. -/
theorem norm_piInftyVNAEntry_le (T : lp H 2 →L[ℂ] lp H 2) (α β : Γ) :
    ‖piInftyVNAEntry T α β‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦
    calc ‖piInftyVNAEntry T α β x‖ = ‖T (piInftyVNAIncl β x) α‖ := rfl
      _ ≤ ‖T (piInftyVNAIncl β x)‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) _ α
      _ ≤ ‖T‖ * ‖piInftyVNAIncl β x‖ := T.le_opNorm _
      _ = ‖T‖ * ‖x‖ := by rw [norm_piInftyVNAIncl_apply]

/-- Two bounded operators on $\ell^2(\Gamma, H)$ with identical block entries are equal. -/
theorem ext_piInftyVNAEntry {A B : lp H 2 →L[ℂ] lp H 2}
    (h : ∀ α β : Γ, piInftyVNAEntry A α β = piInftyVNAEntry B α β) : A = B := by
  let _ := Classical.decEq Γ
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun β ↦ ?_
  ext x α; exact DFunLike.congr_fun (h α β) x

variable [∀ α, CompleteSpace (H α)]
@[simp] theorem piInftyVNAEntry_star (T : lp H 2 →L[ℂ] lp H 2) (α β : Γ) :
    piInftyVNAEntry (star T) α β = (piInftyVNAEntry T β α).adjoint := by
  simp only [piInftyVNAEntry_def, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_comp, adjoint_piInftyVNAIncl, adjoint_piInftyVNACoord,
    ContinuousLinearMap.comp_assoc]
end PiInftyEntries

section PiInftyVNA

variable {Γ : Type*} {H : Γ → Type*}
  [∀ α, NormedAddCommGroup (H α)] [∀ α, InnerProductSpace ℂ (H α)]

private lemma piInftyVNAEntry_mapCLM_self (f : ∀ α, H α →L[ℂ] H α) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ α, ‖f α‖ ≤ C) (α : Γ) : piInftyVNAEntry (lp.mapCLM 2 f hC hf) α α = f α := by
  ext x; simp [piInftyVNAIncl_apply]

private lemma piInftyVNAEntry_mapCLM_of_ne (f : ∀ α, H α →L[ℂ] H α) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ α, ‖f α‖ ≤ C) {α β : Γ} (hαβ : α ≠ β) :
    piInftyVNAEntry (lp.mapCLM 2 f hC hf) α β = 0 := by
  let _ := Classical.decEq Γ; ext x; simp [piInftyVNAIncl_apply, hαβ]

private lemma eq_mapCLM_of_offDiag_zero {T : lp H 2 →L[ℂ] lp H 2}
    (hoff : ∀ α β : Γ, α ≠ β → piInftyVNAEntry T α β = 0) :
    T = lp.mapCLM 2 (fun α ↦ piInftyVNAEntry T α α) (norm_nonneg T)
      (fun α ↦ norm_piInftyVNAEntry_le T α α) := by
  refine ext_piInftyVNAEntry fun α β ↦ ?_
  by_cases hαβ : α = β
  · subst hαβ; rw [piInftyVNAEntry_mapCLM_self]
  · rw [hoff α β hαβ, piInftyVNAEntry_mapCLM_of_ne _ _ _ hαβ]

private lemma mul_eq_mapCLM_of_offDiag_zero {S T : lp H 2 →L[ℂ] lp H 2}
    (hoffS : ∀ α β : Γ, α ≠ β → piInftyVNAEntry S α β = 0)
    (hoffT : ∀ α β : Γ, α ≠ β → piInftyVNAEntry T α β = 0) :
    S * T = lp.mapCLM 2 (fun α ↦ piInftyVNAEntry S α α * piInftyVNAEntry T α α)
      (mul_nonneg (norm_nonneg S) (norm_nonneg T)) (fun α ↦ (norm_mul_le _ _).trans
        (mul_le_mul (norm_piInftyVNAEntry_le S α α) (norm_piInftyVNAEntry_le T α α)
          (norm_nonneg _) (norm_nonneg _))) := by
  conv_lhs => rw [eq_mapCLM_of_offDiag_zero hoffS, eq_mapCLM_of_offDiag_zero hoffT]
  ext ξ α; simp

variable [∀ α, CompleteSpace (H α)]

private lemma centralizer_piInfty_set (M : ∀ α, VonNeumannAlgebra (H α)) :
    ({T : lp H 2 →L[ℂ] lp H 2 | (∀ α β : Γ, α ≠ β → piInftyVNAEntry T α β = 0) ∧
        (∀ α : Γ, piInftyVNAEntry T α α ∈ M α)}).centralizer =
      {T : lp H 2 →L[ℂ] lp H 2 | (∀ α β : Γ, α ≠ β → piInftyVNAEntry T α β = 0) ∧
        (∀ α : Γ, piInftyVNAEntry T α α ∈ (M α).commutant)} := by
  classical
  ext S; simp only [Set.mem_centralizer_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨fun α β hαβ ↦ ?_, fun α ↦ mem_commutant_iff.mpr fun a ha ↦ ?_⟩, ?_⟩
  · let P : lp H 2 →L[ℂ] lp H 2 := lp.mapCLM 2
      (fun γ ↦ if γ = α then (1 : H γ →L[ℂ] H γ) else 0) zero_le_one fun γ ↦ by
        split_ifs <;> [exact ContinuousLinearMap.norm_id_le; simp]
    ext x; have h1 := congrArg (fun R : lp H 2 →L[ℂ] lp H 2 ↦ piInftyVNAEntry R α β x)
      (h P ⟨fun _ _ h ↦ piInftyVNAEntry_mapCLM_of_ne _ _ _ h, fun γ ↦ by
        rw [piInftyVNAEntry_mapCLM_self]; split_ifs; exacts [(M γ).one_mem, (M γ).zero_mem]⟩)
    simp only [piInftyVNAEntry_apply, mul_apply_eq_comp, P, lp.mapCLM_apply_coe,
      piInftyVNAIncl_apply] at h1; simpa [hαβ.symm] using h1
  · let D : lp H 2 →L[ℂ] lp H 2 := lp.mapCLM 2 (fun γ ↦ if hγ : γ = α then hγ ▸ a else 0)
      (norm_nonneg a) fun γ ↦ by split_ifs with hγ <;> [ (subst hγ; exact le_rfl); simp ]
    have hDi (x : H α) : D (piInftyVNAIncl α x) = piInftyVNAIncl α (a x) := by
      ext γ; by_cases hγ : γ = α <;> simp [D, piInftyVNAIncl_apply, hγ]
    ext x; have h1 := congrArg (fun R : lp H 2 →L[ℂ] lp H 2 ↦ piInftyVNAEntry R α α x)
      (h D ⟨fun _ _ h ↦ piInftyVNAEntry_mapCLM_of_ne _ _ _ h, fun γ ↦ by
        rw [piInftyVNAEntry_mapCLM_self]
        split_ifs with hγ <;> [ (subst hγ; exact ha); exact (M γ).zero_mem ]⟩)
    simpa only [piInftyVNAEntry_apply, mul_apply_eq_comp, hDi, D, lp.mapCLM_apply_coe,
      ↓reduceDIte] using h1
  · rintro ⟨hoffS, hdiagS⟩ T ⟨hoffT, hdiagT⟩
    rw [mul_eq_mapCLM_of_offDiag_zero hoffT hoffS, mul_eq_mapCLM_of_offDiag_zero hoffS hoffT]
    ext ξ α; simp only [lp.mapCLM_apply_coe, mul_apply_eq_comp]
    exact congrArg (fun C : H α →L[ℂ] H α ↦ C (ξ α)) (mem_commutant_iff.mp (hdiagS α) _ (hdiagT α))

/-- The $\ell^\infty$-direct sum von Neumann algebra
$\bigoplus_{\alpha \in \Gamma}^{\ell^\infty} M_\alpha$ on $\ell^2(\Gamma, H)$, consisting of
block-diagonal bounded operators whose diagonal entries lie in $M_\alpha$. -/
noncomputable def piInftyVNA (M : ∀ α, VonNeumannAlgebra (H α)) : VonNeumannAlgebra (lp H 2) where
  toStarSubalgebra :=
    { carrier := {T : lp H 2 →L[ℂ] lp H 2 | (∀ α β : Γ, α ≠ β → piInftyVNAEntry T α β = 0) ∧
        (∀ α : Γ, piInftyVNAEntry T α α ∈ M α)}
      mul_mem' := fun {S T} hS hT ↦ by
        rw [mul_eq_mapCLM_of_offDiag_zero hS.1 hT.1]
        exact ⟨fun _ _ h ↦ piInftyVNAEntry_mapCLM_of_ne _ _ _ h, fun α ↦ by
          rw [piInftyVNAEntry_mapCLM_self]; exact mul_mem (hS.2 α) (hT.2 α)⟩
      one_mem' := ⟨fun _ _ h ↦ piInftyVNAEntry_one_of_ne h, fun α ↦ by
        rw [piInftyVNAEntry_one_self]; exact (M α).one_mem⟩
      add_mem' := fun {S T} hS hT ↦
        ⟨fun α β h ↦ by rw [piInftyVNAEntry_add, hS.1 α β h, hT.1 α β h, add_zero],
         fun α ↦ by rw [piInftyVNAEntry_add]; exact add_mem (hS.2 α) (hT.2 α)⟩
      zero_mem' := ⟨fun α β _ ↦ piInftyVNAEntry_zero α β, fun α ↦ by
        rw [piInftyVNAEntry_zero]; exact (M α).zero_mem⟩
      algebraMap_mem' := fun c ↦
        ⟨fun α β h ↦ by rw [Algebra.algebraMap_eq_smul_one, piInftyVNAEntry_smul,
            piInftyVNAEntry_one_of_ne h, smul_zero],
         fun α ↦ by rw [Algebra.algebraMap_eq_smul_one, piInftyVNAEntry_smul,
            piInftyVNAEntry_one_self]; simpa [Algebra.algebraMap_eq_smul_one] using
            (M α).algebraMap_mem c⟩
      star_mem' := fun {T} hT ↦
        ⟨fun α β h ↦ by rw [piInftyVNAEntry_star, hT.1 β α h.symm, map_zero], fun α ↦ by
          rw [piInftyVNAEntry_star, ← ContinuousLinearMap.star_eq_adjoint]
          exact star_mem (hT.2 α)⟩ }
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer {T : lp H 2 →L[ℂ] lp H 2 |
      (∀ α β : Γ, α ≠ β → piInftyVNAEntry T α β = 0) ∧ ∀ α, piInftyVNAEntry T α α ∈ M α}) = _
    rw [centralizer_piInfty_set M, centralizer_piInfty_set (fun α ↦ (M α).commutant)]
    ext T; simp only [Set.mem_ofPred_eq, commutant_commutant]

@[simp, grind =] theorem mem_piInftyVNA_iff {M : ∀ α, VonNeumannAlgebra (H α)}
    {T : lp H 2 →L[ℂ] lp H 2} :
    T ∈ piInftyVNA M ↔ (∀ α β : Γ, α ≠ β → piInftyVNAEntry T α β = 0) ∧
      (∀ α : Γ, piInftyVNAEntry T α α ∈ M α) := Iff.rfl

/-- Assemble a uniformly norm-bounded family `f : ∀ α, M α` into a block-diagonal element of
`piInftyVNA M`. -/
noncomputable def piInftyVNADiag {M : ∀ α, VonNeumannAlgebra (H α)} (f : ∀ α, M α) {C : ℝ}
    (hC : ∀ α, ‖f α‖ ≤ C) : piInftyVNA M :=
  ⟨lp.mapCLM 2 (fun α ↦ (f α : H α →L[ℂ] H α)) (le_max_right C 0)
      (fun α ↦ (hC α).trans (le_max_left C 0)),
    ⟨fun _ _ h ↦ piInftyVNAEntry_mapCLM_of_ne (fun γ ↦ (f γ : H γ →L[ℂ] H γ))
      (le_max_right C 0) (fun γ ↦ (hC γ).trans (le_max_left C 0)) h,
     fun α ↦ by rw [piInftyVNAEntry_mapCLM_self (fun γ ↦ (f γ : H γ →L[ℂ] H γ))
       (le_max_right C 0) (fun γ ↦ (hC γ).trans (le_max_left C 0))]; exact (f α).2⟩⟩

@[simp] theorem piInftyVNA_diag_apply {M : ∀ α, VonNeumannAlgebra (H α)} (f : ∀ α, M α) {C : ℝ}
    (hC : ∀ α, ‖f α‖ ≤ C) (ξ : lp H 2) (α : Γ) :
    (piInftyVNADiag f hC : lp H 2 →L[ℂ] lp H 2) ξ α = (f α : H α →L[ℂ] H α) (ξ α) := by rfl

@[simp] theorem piInftyVNA_diag_entry {M : ∀ α, VonNeumannAlgebra (H α)} (f : ∀ α, M α) {C : ℝ}
    (hC : ∀ α, ‖f α‖ ≤ C) (α : Γ) :
    piInftyVNAEntry (piInftyVNADiag f hC : lp H 2 →L[ℂ] lp H 2) α α = (f α : H α →L[ℂ] H α) :=
  piInftyVNAEntry_mapCLM_self (fun γ ↦ (f γ : H γ →L[ℂ] H γ))
    (le_max_right C 0) (fun β ↦ (hC β).trans (le_max_left C 0)) α

/-- Off-diagonal block entries of `piInftyVNADiag f hC` vanish. -/
theorem piInftyVNA_diag_entry_of_ne {M : ∀ α, VonNeumannAlgebra (H α)} (f : ∀ α, M α) {C : ℝ}
    (hC : ∀ α, ‖f α‖ ≤ C) {α β : Γ} (hαβ : α ≠ β) :
    piInftyVNAEntry (piInftyVNADiag f hC : lp H 2 →L[ℂ] lp H 2) α β = 0 :=
  piInftyVNAEntry_mapCLM_of_ne (fun γ ↦ (f γ : H γ →L[ℂ] H γ))
    (le_max_right C 0) (fun γ ↦ (hC γ).trans (le_max_left C 0)) hαβ

/-- Every element `T : piInftyVNA M` is canonically reassembled from its diagonal block entries
via `piInftyVNADiag`. -/
theorem piInftyVNADiag_eq_self {M : ∀ α, VonNeumannAlgebra (H α)} (T : piInftyVNA M) :
    piInftyVNADiag (fun α ↦ (⟨piInftyVNAEntry T.1 α α, (mem_piInftyVNA_iff.mp T.2).2 α⟩ : M α))
      (fun α ↦ norm_piInftyVNAEntry_le T.1 α α) = T := by
  let f : ∀ α, M α := fun α ↦ ⟨piInftyVNAEntry T.1 α α, (mem_piInftyVNA_iff.mp T.2).2 α⟩
  have hC : ∀ α, ‖f α‖ ≤ ‖T.1‖ := fun α ↦ norm_piInftyVNAEntry_le T.1 α α
  refine Subtype.ext (ext_piInftyVNAEntry fun α β ↦ ?_)
  by_cases hαβ : α = β
  · subst hαβ; exact piInftyVNA_diag_entry f hC α
  · rw [piInftyVNA_diag_entry_of_ne f hC hαβ, (mem_piInftyVNA_iff.mp T.2).1 α β hαβ]

/-- Every element of `piInftyVNA M` arises as `piInftyVNADiag f hC` for a uniformly bounded
family `f : ∀ α, M α`. -/
theorem piInftyVNADiag_surjective {M : ∀ α, VonNeumannAlgebra (H α)} (T : piInftyVNA M) :
    ∃ (f : ∀ α, M α) (C : ℝ) (hC : ∀ α, ‖f α‖ ≤ C), piInftyVNADiag f hC = T :=
  ⟨fun α ↦ ⟨piInftyVNAEntry T.1 α α, (mem_piInftyVNA_iff.mp T.2).2 α⟩, ‖T.1‖,
    fun α ↦ norm_piInftyVNAEntry_le T.1 α α, piInftyVNADiag_eq_self T⟩

private lemma piInftyVNA_mul_entry {M : ∀ α, VonNeumannAlgebra (H α)} (S T : piInftyVNA M)
    (α : Γ) : piInftyVNAEntry (S * T).1 α α =
      piInftyVNAEntry S.1 α α * piInftyVNAEntry T.1 α α := by
  change piInftyVNAEntry (S.1 * T.1) α α = _
  rw [mul_eq_mapCLM_of_offDiag_zero (mem_piInftyVNA_iff.mp S.2).1
    (mem_piInftyVNA_iff.mp T.2).1, piInftyVNAEntry_mapCLM_self]

private lemma piInftyVNA_star_entry {M : ∀ α, VonNeumannAlgebra (H α)} (T : piInftyVNA M)
    (α : Γ) : piInftyVNAEntry (star T).1 α α = star (piInftyVNAEntry T.1 α α) := by
  change piInftyVNAEntry (star T.1) α α = _
  rw [piInftyVNAEntry_star, ← ContinuousLinearMap.star_eq_adjoint]

section FinStarAlgEquiv
variable (n : ℕ) (H : Fin n → Type*) [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] (M : ∀ i, VonNeumannAlgebra (H i))

/-- Canonical unital `⋆`-algebra isomorphism `piInftyVNA M ≃⋆ₐ[ℂ] ∀ i : Fin n, M i`. -/
noncomputable def piInftyVNAFinStarAlgEquiv : piInftyVNA M ≃⋆ₐ[ℂ] ∀ i : Fin n, M i where
  toFun T i := ⟨piInftyVNAEntry T.1 i i, (mem_piInftyVNA_iff.mp T.2).2 i⟩
  invFun f := piInftyVNADiag f (C := ∑ i : Fin n, ‖f i‖) fun i ↦
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (f j)) (Finset.mem_univ i)
  left_inv := piInftyVNADiag_eq_self
  right_inv f := funext fun i ↦ Subtype.ext (piInftyVNA_diag_entry f _ i)
  map_mul' S T := funext fun i ↦ Subtype.ext (piInftyVNA_mul_entry S T i)
  map_add' S T := funext fun i ↦ Subtype.ext (piInftyVNAEntry_add S.1 T.1 i i)
  map_smul' c T := funext fun i ↦ Subtype.ext (piInftyVNAEntry_smul c T.1 i i)
  map_star' T := funext fun i ↦ Subtype.ext (piInftyVNA_star_entry T i)

@[simp] theorem piInftyVNAFinStarAlgEquiv_apply (T : piInftyVNA M) (i : Fin n) :
    piInftyVNAFinStarAlgEquiv n H M T i =
      ⟨piInftyVNAEntry T.1 i i, (mem_piInftyVNA_iff.mp T.2).2 i⟩ := by rfl

@[simp] theorem piInftyVNAFinStarAlgEquiv_symm_apply (f : ∀ i : Fin n, M i) (i : Fin n) :
    piInftyVNAEntry ((piInftyVNAFinStarAlgEquiv n H M).symm f : lp H 2 →L[ℂ] lp H 2) i i =
      (f i : H i →L[ℂ] H i) := by simp [piInftyVNAFinStarAlgEquiv]
end FinStarAlgEquiv

/-- An $\ell^\infty$-direct sum of commutative von Neumann algebras is commutative. -/
theorem isMulComm_piInftyVNA {M : ∀ α, VonNeumannAlgebra (H α)}
    (hcomm : ∀ α (x y : M α), x * y = y * x) (x y : piInftyVNA M) : x * y = y * x := by
  refine Subtype.ext (ext_piInftyVNAEntry fun α β ↦ ?_)
  by_cases hαβ : α = β
  · subst hαβ; rw [piInftyVNA_mul_entry, piInftyVNA_mul_entry]
    exact congrArg Subtype.val (hcomm α ⟨_, (mem_piInftyVNA_iff.mp x.2).2 α⟩
      ⟨_, (mem_piInftyVNA_iff.mp y.2).2 α⟩)
  · exact ((mem_piInftyVNA_iff.mp (x * y).2).1 α β hαβ).trans
      ((mem_piInftyVNA_iff.mp (y * x).2).1 α β hαβ).symm

/-- An $\ell^\infty$-direct sum of Murray–von Neumann Type I von Neumann algebras is Type I. -/
theorem isTypeI_piInftyVNA {M : ∀ α, VonNeumannAlgebra (H α)}
    (hI : ∀ α, (M α).IsTypeI) : (piInftyVNA M).IsTypeI := by
  classical
  intro z hz hzc
  obtain ⟨α₀, β₀, hαβ₀⟩ : ∃ α β : Γ, piInftyVNAEntry z.1 α β ≠ 0 := by
    by_contra! hall; exact hz (Subtype.ext (ext_piInftyVNAEntry fun α β ↦ by simp [hall α β]))
  have hα₀_eq_β₀ : α₀ = β₀ := by_contra fun hne ↦ hαβ₀ ((mem_piInftyVNA_iff.mp z.2).1 α₀ β₀ hne)
  subst β₀
  let z₀ : M α₀ := ⟨piInftyVNAEntry z.1 α₀ α₀, (mem_piInftyVNA_iff.mp z.2).2 α₀⟩
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hαβ₀ (congrArg Subtype.val h0)
  let emb {β : Γ} (b : M β) : piInftyVNA M :=
    piInftyVNADiag (fun γ ↦ if hγ : γ = β then hγ ▸ b else 0) (C := ‖b‖) fun γ ↦ by
      split_ifs with hγ <;> [ (subst hγ; exact le_rfl); simp ]
  have hemb {β : Γ} (b : M β) : piInftyVNAEntry (emb b).1 β β = b.1 := by simp [emb]
  have hz₀_cent : IsCentralProjection z₀ := ⟨isStarProjection_iff'.mpr
    ⟨Subtype.ext <| (piInftyVNA_mul_entry z z α₀).symm.trans (congrArg
        (fun S : piInftyVNA M ↦ piInftyVNAEntry S.1 α₀ α₀) hzc.1.isIdempotentElem.eq),
     Subtype.ext <| (piInftyVNA_star_entry z α₀).symm.trans (congrArg
        (fun S : piInftyVNA M ↦ piInftyVNAEntry S.1 α₀ α₀) (isStarProjection_iff'.mp hzc.1).2)⟩,
    fun a ↦ Subtype.ext <| by
      have hc := congrArg (fun S : piInftyVNA M ↦ piInftyVNAEntry S.1 α₀ α₀) (hzc.2 (emb a))
      rwa [piInftyVNA_mul_entry, piInftyVNA_mul_entry, hemb] at hc⟩
  obtain ⟨p₀, hp₀_ne, hp₀_le, hp₀_ab⟩ := hI α₀ z₀ hz₀_ne hz₀_cent
  let p : piInftyVNA M := emb p₀
  have hp_ne : p ≠ 0 := fun hp0 ↦ hp₀_ne <| Subtype.ext <| by
    have h1 := congrArg (fun S : piInftyVNA M ↦ piInftyVNAEntry S.1 α₀ α₀) hp0; rwa [hemb] at h1
  have heq {u v : piInftyVNA M} (h0 : piInftyVNAEntry u.1 α₀ α₀ = piInftyVNAEntry v.1 α₀ α₀)
      (hrest : ∀ γ, γ ≠ α₀ → piInftyVNAEntry u.1 γ γ = piInftyVNAEntry v.1 γ γ) : u = v :=
    Subtype.ext <| ext_piInftyVNAEntry fun γ δ ↦ by
      by_cases hγδ : γ = δ
      · subst hγδ; exact if hγ : γ = α₀ then (by subst hγ; exact h0) else hrest γ hγ
      · exact ((mem_piInftyVNA_iff.mp u.2).1 γ δ hγδ).trans
          ((mem_piInftyVNA_iff.mp v.2).1 γ δ hγδ).symm
  refine ⟨p, hp_ne, heq (by rw [piInftyVNA_mul_entry, hemb]; exact congrArg Subtype.val hp₀_le)
      (fun γ hγ ↦ by rw [piInftyVNA_mul_entry]; simp [p, emb, hγ]), isStarProjection_iff'.mpr
    ⟨heq (by
        rw [piInftyVNA_mul_entry, hemb]; exact congrArg Subtype.val hp₀_ab.1.isIdempotentElem.eq)
        (fun γ hγ ↦ by rw [piInftyVNA_mul_entry]; simp [p, emb, hγ]),
     heq (by
        rw [piInftyVNA_star_entry, hemb]
        exact congrArg Subtype.val (isStarProjection_iff'.mp hp₀_ab.1).2)
       (fun γ hγ ↦ by rw [piInftyVNA_star_entry]; simp [p, emb, hγ])⟩,
    fun x y ↦ heq ?_ fun γ hγ ↦ by simp only [piInftyVNA_mul_entry]; simp [p, emb, hγ]⟩
  simp only [piInftyVNA_mul_entry]; simpa [p, emb] using congrArg Subtype.val
    (hp₀_ab.2 ⟨_, (mem_piInftyVNA_iff.mp x.2).2 α₀⟩ ⟨_, (mem_piInftyVNA_iff.mp y.2).2 α₀⟩)

end PiInftyVNA

section BoundedDimDecomposition

section LpSigma
variable {ι : Type*} {κ : ι → Type*} (F : (i : ι) → κ i → Type*)
  [∀ i j, NormedAddCommGroup (F i j)] [∀ i j, InnerProductSpace ℂ (F i j)]

private noncomputable def lpSigmaIncl (p : (i : ι) × κ i) :
    F p.1 p.2 →ₗᵢ[ℂ] lp (fun i ↦ lp (F i) 2) 2 :=
  ⟨((piInftyVNAIncl (H := fun i ↦ lp (F i) 2) p.1).comp (piInftyVNAIncl p.2)).toLinearMap,
    fun x ↦ (norm_piInftyVNAIncl_apply (H := fun i ↦ lp (F i) 2) p.1 _).trans
      (norm_piInftyVNAIncl_apply p.2 x)⟩

private lemma lpSigmaIncl_apply (i : ι) (j : κ i) (x : F i j) :
    lpSigmaIncl F ⟨i, j⟩ x =
      piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i (piInftyVNAIncl j x) := rfl

private lemma isHilbertSum_lpSigmaIncl [∀ i j, CompleteSpace (F i j)] :
    IsHilbertSum ℂ (fun p : (i : ι) × κ i ↦ F p.1 p.2) (lpSigmaIncl F) := by
  refine IsHilbertSum.mk ?_ fun ξ _ ↦ ?_
  · rintro ⟨i, j₁⟩ ⟨i', j₂⟩ hpq x y; rw [lpSigmaIncl_apply, lpSigmaIncl_apply]
    by_cases h1 : i = i'
    · subst h1; rw [inner_piInftyVNAIncl_incl_self]
      exact inner_piInftyVNAIncl_incl_of_ne (fun h2 ↦ hpq (by subst h2; rfl)) _ _
    · exact inner_piInftyVNAIncl_incl_of_ne h1 _ _
  · let S : Submodule ℂ (lp (fun i ↦ lp (F i) 2) 2) :=
      (⨆ p : (i : ι) × κ i, LinearMap.range (lpSigmaIncl F p).toLinearMap).topologicalClosure
    have hc (i : ι) : piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i (ξ i) ∈ S := by
      have hs := (piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i).hasSum (hasSum_piInftyVNAIncl (ξ i))
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun _ ↦
        SetLike.mem_coe.mpr (sum_mem fun j _ ↦ Submodule.mem_iSup_of_mem ⟨i, j⟩ ⟨ξ i j, rfl⟩))
    rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
    exact mem_closure_of_tendsto (hasSum_piInftyVNAIncl ξ)
      (Filter.Eventually.of_forall fun _ ↦ SetLike.mem_coe.mpr (sum_mem fun i _ ↦ hc i))

private noncomputable def lpSigmaEquiv [∀ i j, CompleteSpace (F i j)] :
    lp (fun i ↦ lp (F i) 2) 2 ≃ₗᵢ[ℂ] lp (fun p : (i : ι) × κ i ↦ F p.1 p.2) 2 :=
  (isHilbertSum_lpSigmaIncl F).linearIsometryEquiv

private lemma lpSigmaEquiv_symm_single [∀ i j, CompleteSpace (F i j)] (i : ι) (j : κ i)
    (x : F i j) : (lpSigmaEquiv F).symm (piInftyVNAIncl ⟨i, j⟩ x) =
      piInftyVNAIncl (H := fun r ↦ lp (F r) 2) i (piInftyVNAIncl j x) := by
  rw [piInftyVNAIncl_apply]; let _ := Classical.decEq ((i : ι) × κ i)
  exact (isHilbertSum_lpSigmaIncl F).linearIsometryEquiv_symm_apply_single (i := ⟨i, j⟩) x
end LpSigma

section HetBlock
variable {ι₁ ι₂ : Type*} {E : ι₁ → Type*} {F : ι₂ → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, InnerProductSpace ℂ (F j)]
private noncomputable def hetBlockEntry (T : lp E 2 →L[ℂ] lp F 2) (j : ι₂) (i : ι₁) :
    E i →L[ℂ] F j := piInftyVNACoord j ∘L T ∘L piInftyVNAIncl i

private lemma hetBlockEntry_apply (T : lp E 2 →L[ℂ] lp F 2) (j : ι₂) (i : ι₁) (x : E i) :
    hetBlockEntry T j i x = T (piInftyVNAIncl i x) j := rfl

private lemma hetBlockEntry_zero (j : ι₂) (i : ι₁) :
    hetBlockEntry (0 : lp E 2 →L[ℂ] lp F 2) j i = 0 := by ext x; simp [hetBlockEntry_apply]

private lemma eq_zero_of_hetBlockEntry_eq_zero {A : lp E 2 →L[ℂ] lp F 2}
    (h : ∀ j i, hetBlockEntry A j i = 0) : A = 0 := by
  let _ := Classical.decEq ι₁
  refine lp.ext_continuousLinearMap (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) fun i ↦ ?_
  ext x j; exact DFunLike.congr_fun (h j i) x
end HetBlock

private lemma hetBlockEntry_eq_indexedMatrixVNAEntry {J L : Type*} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] (S : lp (fun _ : J ↦ L) 2 →L[ℂ] lp (fun _ : J ↦ L) 2) (i j : J) :
    hetBlockEntry S i j = indexedMatrixVNAEntry S i j := by
  ext x; simp only [hetBlockEntry_apply, indexedMatrixVNAEntry_apply, piInftyVNAIncl_apply,
    indexedMatrixVNAIncl_apply]

section Equiv
private lemma card_fiber_pos {J : Type*} (h : Nonempty J ∧ Finite J) : 0 < Nat.card J := by
  have := h.1; have := h.2; exact Nat.card_pos

private noncomputable def boundedDimFin {J : Type*} {N : ℕ}
    (h : Nonempty J ∧ Finite J ∧ Nat.card J ≤ N) : Fin N := ⟨Nat.card J - 1,
  (Nat.sub_lt_of_pos_le zero_lt_one
    (Nat.succ_le_of_lt (card_fiber_pos ⟨h.1, h.2.1⟩))).trans_le h.2.2⟩

private lemma card_fiber_eq_succ {J : Type*} {N : ℕ}
    (h : Nonempty J ∧ Finite J ∧ Nat.card J ≤ N) : Nat.card J = (boundedDimFin h).1 + 1 :=
  (Nat.sub_add_cancel (card_fiber_pos ⟨h.1, h.2.1⟩)).symm

variable {Γ : Type*} {K : Γ → Type*}
  [∀ α, NormedAddCommGroup (K α)] [∀ α, InnerProductSpace ℂ (K α)] (I : Γ → Type*) (N : ℕ)

private noncomputable def boundedDimTripleIncl (k : Fin N) (r : Fin (k.1 + 1))
    (α : {α : Γ // Nat.card (I α) = k.1 + 1}) :
    K α.1 →ₗᵢ[ℂ] lp (fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
      lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) 2 where
  toLinearMap := ((piInftyVNAIncl (H := fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
      lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) k).comp
    ((piInftyVNAIncl (H := fun _ : Fin (k.1 + 1) ↦
      lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) r).comp
      (piInftyVNAIncl (H := fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) α))).toLinearMap
  norm_map' x := (norm_piInftyVNAIncl_apply (H := fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
      lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) k _).trans
    ((norm_piInftyVNAIncl_apply (H := fun _ : Fin (k.1 + 1) ↦
      lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) r _).trans
      (norm_piInftyVNAIncl_apply (H := fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) α x))

private lemma boundedDimTripleIncl_apply (k : Fin N) (r : Fin (k.1 + 1))
    (α : {α : Γ // Nat.card (I α) = k.1 + 1}) (x : K α.1) :
    boundedDimTripleIncl (K := K) I N k r α x =
      piInftyVNAIncl (H := fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) k
        (piInftyVNAIncl (H := fun _ : Fin (k.1 + 1) ↦
          lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) r
          (piInftyVNAIncl (H := fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) α x)) := rfl

private lemma boundedDimTripleIncl_ortho {k₁ k₂ : Fin N} {r₁ : Fin (k₁.1 + 1)}
    {r₂ : Fin (k₂.1 + 1)} {α₁ : {α : Γ // Nat.card (I α) = k₁.1 + 1}}
    {α₂ : {α : Γ // Nat.card (I α) = k₂.1 + 1}}
    (hne : k₁ ≠ k₂ ∨ ∃ (h : k₁ = k₂), (h ▸ r₁) ≠ r₂ ∨ α₁.1 ≠ α₂.1) (x : K α₁.1) (y : K α₂.1) :
    ⟪boundedDimTripleIncl (K := K) I N k₁ r₁ α₁ x,
      boundedDimTripleIncl (K := K) I N k₂ r₂ α₂ y⟫_ℂ = 0 := by
  by_cases hk : k₁ = k₂
  · subst hk; rw [boundedDimTripleIncl_apply, boundedDimTripleIncl_apply,
      inner_piInftyVNAIncl_incl_self]
    by_cases hr : r₁ = r₂
    · subst hr; rw [inner_piInftyVNAIncl_incl_self]
      refine inner_piInftyVNAIncl_incl_of_ne (H := fun α : {α : Γ // Nat.card (I α) = k₁.1 + 1} ↦
        K α.1) (fun h ↦ ?_) x y
      rcases hne with hne | ⟨_, hr' | hα'⟩ <;>
        [exact hne rfl; exact hr' rfl; exact hα' (congrArg Subtype.val h)]
    · exact inner_piInftyVNAIncl_incl_of_ne hr _ _
  · exact inner_piInftyVNAIncl_incl_of_ne hk _ _

private lemma inner_boundedDimTripleIncl_left (k : Fin N) (r : Fin (k.1 + 1))
    (α : {α : Γ // Nat.card (I α) = k.1 + 1}) (w : K α.1)
    (z : lp (fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
      lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) 2) :
    ⟪boundedDimTripleIncl (K := K) I N k r α w, z⟫_ℂ = ⟪w, ((z k) r) α⟫_ℂ :=
  (inner_piInftyVNAIncl_left k _ z).trans ((inner_piInftyVNAIncl_left r _ (z k)).trans
    (inner_piInftyVNAIncl_left (H := fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1)
      α w ((z k) r)))

variable (hI : ∀ α, Nonempty (I α) ∧ Finite (I α) ∧ Nat.card (I α) ≤ N)

private noncomputable def boundedDimRhsIncl (p : (α : Γ) × I α) :
    K p.1 →ₗᵢ[ℂ] lp (fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
      lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) 2 :=
  let _ : Finite (I p.1) := (hI p.1).2.1
  boundedDimTripleIncl (K := K) I N (boundedDimFin (hI p.1))
    (Finite.equivFinOfCardEq (card_fiber_eq_succ (hI p.1)) p.2) ⟨p.1, card_fiber_eq_succ (hI p.1)⟩

private lemma boundedDimRhsIncl_apply_eq (k : Fin N) (r : Fin (k.1 + 1))
    (α : {α : Γ // Nat.card (I α) = k.1 + 1}) (x : K α.1) :
    let _ : Finite (I α.1) := (hI α.1).2.1
    boundedDimRhsIncl (K := K) I N hI ⟨α.1, (Finite.equivFinOfCardEq α.2).symm r⟩ x =
      boundedDimTripleIncl (K := K) I N k r α x := by
  have : Finite (I α.1) := (hI α.1).2.1
  have hk : boundedDimFin (hI α.1) = k := by ext; dsimp only [boundedDimFin]; have := α.2; omega
  exact (fun {k₁} (hk₁ : k₁ = k) ↦ by
    subst hk₁; intro h₁; simp : ∀ {k₁} (hk₁ : k₁ = k) (h₁ : Nat.card (I α.1) = k₁.1 + 1),
      boundedDimTripleIncl (K := K) I N k₁
        (Finite.equivFinOfCardEq h₁ ((Finite.equivFinOfCardEq α.2).symm r)) ⟨α.1, h₁⟩ x =
      boundedDimTripleIncl (K := K) I N k r α x) hk _

variable [∀ α, CompleteSpace (K α)]

private lemma isHilbertSum_boundedDimRhsIncl :
    IsHilbertSum ℂ (fun p : (α : Γ) × I α ↦ K p.1) (boundedDimRhsIncl (K := K) I N hI) := by
  refine IsHilbertSum.mk ?_ fun ξ _ ↦ ?_
  · rintro ⟨α₁, i₁⟩ ⟨α₂, i₂⟩ hne x y; dsimp only at x y ⊢
    let _ : Finite (I α₁) := (hI α₁).2.1; let _ : Finite (I α₂) := (hI α₂).2.1
    refine boundedDimTripleIncl_ortho (K := K) I N (k₁ := boundedDimFin (hI α₁))
      (k₂ := boundedDimFin (hI α₂)) (r₁ := Finite.equivFinOfCardEq (card_fiber_eq_succ (hI α₁)) i₁)
      (r₂ := Finite.equivFinOfCardEq (card_fiber_eq_succ (hI α₂)) i₂)
      (α₁ := ⟨α₁, card_fiber_eq_succ (hI α₁)⟩) (α₂ := ⟨α₂, card_fiber_eq_succ (hI α₂)⟩) ?_ x y
    by_cases hk : boundedDimFin (hI α₁) = boundedDimFin (hI α₂)
    · refine Or.inr ⟨hk, ?_⟩
      by_cases hα : α₁ = α₂
      · left; intro heq; subst hα
        exact hne (Sigma.ext rfl (heq_of_eq ((Finite.equivFinOfCardEq _).injective heq)))
      · exact Or.inr hα
    · exact Or.inl hk
  · let S : Submodule ℂ (lp (fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) 2) :=
      (⨆ p : (α : Γ) × I α,
        LinearMap.range (boundedDimRhsIncl (K := K) I N hI p).toLinearMap).topologicalClosure
    have h2 (k : Fin N) (r : Fin (k.1 + 1)) :
        piInftyVNAIncl (H := fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
          lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) k
          (piInftyVNAIncl (H := fun _ : Fin (k.1 + 1) ↦
            lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) r (ξ k r)) ∈ S := by
      have hs := ((piInftyVNAIncl (H := fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) k).comp
        (piInftyVNAIncl (H := fun _ : Fin (k.1 + 1) ↦
          lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) r)).hasSum
        (hasSum_piInftyVNAIncl (ξ k r))
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun _ ↦
        SetLike.mem_coe.mpr (sum_mem fun α _ ↦ ?_))
      have : Finite (I α.1) := (hI α.1).2.1
      exact Submodule.mem_iSup_of_mem ⟨α.1, (Finite.equivFinOfCardEq α.2).symm r⟩
        ⟨ξ k r α, boundedDimRhsIncl_apply_eq I N hI k r α (ξ k r α)⟩
    have h1 (k : Fin N) : piInftyVNAIncl (H := fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) k (ξ k) ∈ S := by
      have hs := (piInftyVNAIncl (H := fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) k).hasSum
        (hasSum_piInftyVNAIncl (ξ k))
      rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
      exact mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun _ ↦
        SetLike.mem_coe.mpr (sum_mem fun r _ ↦ h2 k r))
    rw [← SetLike.mem_coe, ← (Submodule.isClosed_topologicalClosure _).closure_eq]
    exact mem_closure_of_tendsto (hasSum_piInftyVNAIncl ξ)
      (Filter.Eventually.of_forall fun _ ↦ SetLike.mem_coe.mpr (sum_mem fun k _ ↦ h1 k))

/-- Canonical unitary equivalence rearranging the nested $\ell^2$-direct sum over fibers `(I α)`
by uniform cardinality bound `N` into finite-dimensional fibers grouped by cardinality. -/
noncomputable def boundedDimUnitaryEquiv :
    lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2 ≃ₗᵢ[ℂ]
      lp (fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) 2 :=
  (lpSigmaEquiv (fun (α : Γ) (_ : I α) ↦ K α)).trans
    (isHilbertSum_boundedDimRhsIncl (K := K) I N hI).linearIsometryEquiv.symm

private lemma boundedDimUnitaryEquiv_symm_single (k : Fin N) (r : Fin (k.1 + 1))
    (α : {α : Γ // Nat.card (I α) = k.1 + 1}) (x : K α.1) :
    (boundedDimUnitaryEquiv (K := K) I N hI).symm (boundedDimTripleIncl (K := K) I N k r α x) =
      let _ : Finite (I α.1) := (hI α.1).2.1
      piInftyVNAIncl (H := fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) α.1
        (piInftyVNAIncl ((Finite.equivFinOfCardEq α.2).symm r) x) := by
  have : Finite (I α.1) := (hI α.1).2.1
  let hs := isHilbertSum_boundedDimRhsIncl (K := K) I N hI
  let p : (α : Γ) × I α := ⟨α.1, (Finite.equivFinOfCardEq α.2).symm r⟩
  change (lpSigmaEquiv (fun (α : Γ) (_ : I α) ↦ K α)).symm (hs.linearIsometryEquiv _) = _
  rw [← boundedDimRhsIncl_apply_eq I N hI k r α x]
  have h1 : hs.linearIsometryEquiv (boundedDimRhsIncl (K := K) I N hI p x) =
      piInftyVNAIncl p x := by
    let _ := Classical.decEq ((α : Γ) × I α)
    have h0 := hs.linearIsometryEquiv_symm_apply_single (i := p) x
    rw [← piInftyVNAIncl_apply] at h0; exact (hs.linearIsometryEquiv.symm_apply_eq.mp h0).symm
  rw [h1, lpSigmaEquiv_symm_single]

private lemma inner_eq_symm_map_left {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (f : E ≃ₗᵢ[ℂ] F) (x : F) (y : E) :
    ⟪x, f y⟫_ℂ = ⟪f.symm x, y⟫_ℂ := by simpa using f.inner_map_map (f.symm x) y

private lemma boundedDimUnitaryEquiv_triple_entry
    (T : lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2 →L[ℂ]
      lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2)
    (k₁ k₂ : Fin N) (r₁ : Fin (k₁.1 + 1)) (r₂ : Fin (k₂.1 + 1))
    (α₁ : {α : Γ // Nat.card (I α) = k₁.1 + 1}) (α₂ : {α : Γ // Nat.card (I α) = k₂.1 + 1}) :
    let _ : Finite (I α₁.1) := (hI α₁.1).2.1; let _ : Finite (I α₂.1) := (hI α₂.1).2.1
    hetBlockEntry (hetBlockEntry (piInftyVNAEntry
      ((boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv T) k₁ k₂) r₁ r₂) α₁ α₂ =
      hetBlockEntry (piInftyVNAEntry T α₁.1 α₂.1)
        ((Finite.equivFinOfCardEq α₁.2).symm r₁) ((Finite.equivFinOfCardEq α₂.2).symm r₂) := by
  have : Finite (I α₁.1) := (hI α₁.1).2.1; have : Finite (I α₂.1) := (hI α₂.1).2.1
  ext x; apply ext_inner_left ℂ; intro w
  let U := boundedDimUnitaryEquiv (K := K) I N hI
  let v₂ := piInftyVNAIncl (H := fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) α₂.1
    (piInftyVNAIncl ((Finite.equivFinOfCardEq α₂.2).symm r₂) x)
  have hL : ⟪w, hetBlockEntry (hetBlockEntry (piInftyVNAEntry (U.conjStarAlgEquiv T) k₁ k₂) r₁ r₂)
      α₁ α₂ x⟫_ℂ = ⟪boundedDimTripleIncl (K := K) I N k₁ r₁ α₁ w, U (T v₂)⟫_ℂ := by
    have hval : hetBlockEntry (hetBlockEntry (piInftyVNAEntry (U.conjStarAlgEquiv T) k₁ k₂) r₁ r₂)
        α₁ α₂ x = ((U (T v₂)) k₁) r₁ α₁ := by
      rw [hetBlockEntry_apply, hetBlockEntry_apply, piInftyVNAEntry_apply,
        LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      change (U (T (U.symm (boundedDimTripleIncl (K := K) I N k₂ r₂ α₂ x)))) k₁ r₁ α₁ = _
      rw [boundedDimUnitaryEquiv_symm_single]
    rw [hval, inner_boundedDimTripleIncl_left]
  have hR : ⟪w, hetBlockEntry (piInftyVNAEntry T α₁.1 α₂.1)
      ((Finite.equivFinOfCardEq α₁.2).symm r₁) ((Finite.equivFinOfCardEq α₂.2).symm r₂) x⟫_ℂ =
      ⟪piInftyVNAIncl (H := fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) α₁.1
        (piInftyVNAIncl ((Finite.equivFinOfCardEq α₁.2).symm r₁) w), T v₂⟫_ℂ := by
    simp only [piInftyVNAEntry_apply, hetBlockEntry_apply, inner_piInftyVNAIncl_left, v₂]
  rw [hL, hR, inner_eq_symm_map_left, boundedDimUnitaryEquiv_symm_single]

private lemma mem_boundedDim_iff (A : ∀ α, VonNeumannAlgebra (K α))
    (T : lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2 →L[ℂ]
      lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2) :
    T ∈ piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α)) ↔
      (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv T ∈
        piInftyVNA (fun k : Fin N ↦ indexedMatrixVNA (Fin (k.1 + 1))
          (piInftyVNA (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ A α.1))) := by
  simp only [mem_piInftyVNA_iff, mem_indexedMatrixVNA_iff]
  let U := boundedDimUnitaryEquiv (K := K) I N hI
  constructor
  · rintro ⟨hoff, hdiag⟩
    refine ⟨fun k₁ k₂ hk₁₂ ↦ eq_zero_of_hetBlockEntry_eq_zero fun r₁ r₂ ↦
        eq_zero_of_hetBlockEntry_eq_zero fun α₁ α₂ ↦ ?_,
      fun k r₁ r₂ ↦ ⟨fun α₁ α₂ hα₁₂ ↦ ?_, fun α ↦ ?_⟩⟩
    · have : Finite (I α₁.1) := (hI α₁.1).2.1; have : Finite (I α₂.1) := (hI α₂.1).2.1
      rw [boundedDimUnitaryEquiv_triple_entry, hoff α₁.1 α₂.1 (fun h12 ↦ hk₁₂ <| by
        ext; linarith [α₁.2, α₂.2, congrArg (fun γ ↦ Nat.card (I γ)) h12]),
        hetBlockEntry_zero ((Finite.equivFinOfCardEq α₁.2).symm r₁) _]
    · have : Finite (I α₁.1) := (hI α₁.1).2.1; have : Finite (I α₂.1) := (hI α₂.1).2.1
      change hetBlockEntry (hetBlockEntry (piInftyVNAEntry (U.conjStarAlgEquiv T) k k) r₁ r₂)
        α₁ α₂ = 0
      rw [boundedDimUnitaryEquiv_triple_entry, hoff α₁.1 α₂.1 (fun h ↦ hα₁₂ (Subtype.ext h)),
        hetBlockEntry_zero ((Finite.equivFinOfCardEq α₁.2).symm r₁) _]
    · have : Finite (I α.1) := (hI α.1).2.1
      change hetBlockEntry (hetBlockEntry (piInftyVNAEntry (U.conjStarAlgEquiv T) k k) r₁ r₂)
        α α ∈ A α.1
      rw [boundedDimUnitaryEquiv_triple_entry, hetBlockEntry_eq_indexedMatrixVNAEntry]
      exact hdiag α.1 _ _
  · rintro ⟨hoffR, hdiagR⟩
    refine ⟨fun α₁ α₂ hα₁₂ ↦ eq_zero_of_hetBlockEntry_eq_zero fun i₁ i₂ ↦ ?_, fun α i₁ i₂ ↦ ?_⟩
    · have hback (k₁ k₂ : Fin N) (hk₁ : Nat.card (I α₁) = k₁.1 + 1)
          (hk₂ : Nat.card (I α₂) = k₂.1 + 1) :
          hetBlockEntry (piInftyVNAEntry T α₁ α₂) i₁ i₂ = 0 := by
        have : Finite (I α₁) := (hI α₁).2.1; have : Finite (I α₂) := (hI α₂).2.1
        let r₁ := Finite.equivFinOfCardEq hk₁ i₁; let r₂ := Finite.equivFinOfCardEq hk₂ i₂
        have h1 := boundedDimUnitaryEquiv_triple_entry I N hI T k₁ k₂ r₁ r₂ ⟨α₁, hk₁⟩ ⟨α₂, hk₂⟩
        simp only [r₁, r₂, Equiv.symm_apply_apply] at h1; rw [← h1]
        by_cases hk₁₂ : k₁ = k₂
        · subst hk₁₂; exact (hdiagR k₁ r₁ r₂).1 ⟨α₁, hk₁⟩ ⟨α₂, hk₂⟩
            (fun h ↦ hα₁₂ (congrArg Subtype.val h))
        · rw [hoffR k₁ k₂ hk₁₂, hetBlockEntry_zero r₁ r₂]; exact hetBlockEntry_zero _ _
      exact hback _ _ (card_fiber_eq_succ (hI α₁)) (card_fiber_eq_succ (hI α₂))
    · have : Finite (I α) := (hI α).2.1
      let k := boundedDimFin (hI α); have hk := card_fiber_eq_succ (hI α)
      let r₁ := Finite.equivFinOfCardEq hk i₁; let r₂ := Finite.equivFinOfCardEq hk i₂
      have h1 := boundedDimUnitaryEquiv_triple_entry I N hI T k k r₁ r₂ ⟨α, hk⟩ ⟨α, hk⟩
      simp only [r₁, r₂, Equiv.symm_apply_apply, hetBlockEntry_eq_indexedMatrixVNAEntry] at h1
      rw [← h1]; exact (hdiagR k r₁ r₂).2 ⟨α, hk⟩
end Equiv

section MainEquiv
variable {Γ : Type*} {K : Γ → Type*}
  [∀ α, NormedAddCommGroup (K α)] [∀ α, InnerProductSpace ℂ (K α)] [∀ α, CompleteSpace (K α)]
  (I : Γ → Type*) (N : ℕ) (A : ∀ α, VonNeumannAlgebra (K α))
  (hI : ∀ α, Nonempty (I α) ∧ Finite (I α) ∧ Nat.card (I α) ≤ N)

/-- Canonical unital `⋆`-isomorphism grouping an $\ell^\infty$-direct sum of matrix
amplifications of uniformly bounded finite dimension into finite matrix algebras over
$\ell^\infty$-direct sums indexed by fiber cardinality. -/
noncomputable def piInftyIndexedMatrixVNABoundedDimStarAlgEquiv :
    piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α)) ≃⋆ₐ[ℂ]
      piInftyVNA (fun k : Fin N ↦ indexedMatrixVNA (Fin (k.1 + 1))
        (piInftyVNA (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ A α.1))) where
  toFun T := ⟨(boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv T.1,
    (mem_boundedDim_iff (K := K) I N hI A T.1).mp T.2⟩
  invFun S := ⟨(boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv.symm S.1,
    (mem_boundedDim_iff (K := K) I N hI A _).mpr <| by
      simpa only [StarAlgEquiv.apply_symm_apply] using S.2⟩
  left_inv T := Subtype.ext <|
    (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv.symm_apply_apply T.1
  right_inv S := Subtype.ext <|
    (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv.apply_symm_apply S.1
  map_mul' S T := Subtype.ext <|
    map_mul (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv S.1 T.1
  map_add' S T := Subtype.ext <|
    map_add (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv S.1 T.1
  map_smul' c T := Subtype.ext <|
    map_smul (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv c T.1
  map_star' T := Subtype.ext <|
    map_star (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv T.1

@[simp] theorem piInftyIndexedMatrixVNABoundedDimStarAlgEquiv_apply
    (T : piInftyVNA (fun α ↦ indexedMatrixVNA (I α) (A α))) :
    (piInftyIndexedMatrixVNABoundedDimStarAlgEquiv I N A hI T :
      lp (fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) 2 →L[ℂ]
      lp (fun k : Fin N ↦ lp (fun _ : Fin (k.1 + 1) ↦
        lp (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ K α.1) 2) 2) 2) =
      (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv T.1 := by rfl

@[simp] theorem piInftyIndexedMatrixVNABoundedDimStarAlgEquiv_symm_apply
    (S : piInftyVNA (fun k : Fin N ↦ indexedMatrixVNA (Fin (k.1 + 1))
      (piInftyVNA (fun α : {α : Γ // Nat.card (I α) = k.1 + 1} ↦ A α.1)))) :
    ((piInftyIndexedMatrixVNABoundedDimStarAlgEquiv I N A hI).symm S :
      lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2 →L[ℂ]
      lp (fun α : Γ ↦ lp (fun _ : I α ↦ K α) 2) 2) =
      (boundedDimUnitaryEquiv (K := K) I N hI).conjStarAlgEquiv.symm S.1 := by rfl
end MainEquiv
end BoundedDimDecomposition

end VonNeumannAlgebra
