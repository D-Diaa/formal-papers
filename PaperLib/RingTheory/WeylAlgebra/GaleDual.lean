module

public import PaperLib.RingTheory.WeylAlgebra.Hypergeometric
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Toric Matrices, Gale Duality, and Block-Form GKZ Configurations

This module develops a paper-independent API for integer toric matrices, Gale duality for
GKZ relation lattices `WeylAlgebra.relationLattice`, $\mathrm{GL}$-invariance, and canonical
block-form toric and Gale-dual matrices $(I_n \mid B)$ and $(-B / I_q)$.

## Main declarations

- `WeylAlgebra.IsToricMatrix`, `WeylAlgebra.isToricMatrix_def`, `WeylAlgebra.isToricMatrix_iff`,
  `WeylAlgebra.IsToricMatrix.surjective_mulVec`,
  `WeylAlgebra.IsToricMatrix.exists_homogeneity_form`,
  `WeylAlgebra.sum_eq_zero_of_mem_relationLattice_of_isToricMatrix`,
  `WeylAlgebra.IsToricMatrix.units_mul_left`: toric integer matrices (maximal $\mathbb{Z}$-span
  and existence of a homogeneity linear form) and coordinate-sum vanishing on `relationLattice`.
- `WeylAlgebra.IsGaleDual`, `WeylAlgebra.isGaleDual_def`, `WeylAlgebra.isGaleDual_iff`,
  `WeylAlgebra.IsGaleDual.relationEquiv`, `WeylAlgebra.relationLattice_units_mul`,
  `WeylAlgebra.IsGaleDual.units_mul_left`, `WeylAlgebra.IsGaleDual.mul_units_right`,
  `WeylAlgebra.IsGaleDual.exists_units_mul_eq`: Gale duality between
  $A \in M_{n \times N}(\mathbb{Z})$ and $G \in M_{N \times q}(\mathbb{Z})$, canonical additive
  isomorphism $\mathbb{Z}^q \simeq_+ \mathrm{relationLattice}\,A$, $\mathrm{GL}$-invariance, and
  uniqueness up to right multiplication by $\mathrm{GL}_q(\mathbb{Z})$.
- `WeylAlgebra.blockToricMatrix`, `WeylAlgebra.blockGaleDual`, `WeylAlgebra.blockGammaParam`,
  `WeylAlgebra.blockToricMatrix_mul_blockGaleDual`,
  `WeylAlgebra.isGaleDual_blockToricMatrix_blockGaleDual`,
  `WeylAlgebra.mem_relationLattice_blockToricMatrix_iff`,
  `WeylAlgebra.surjective_mulVec_blockToricMatrix`,
  `WeylAlgebra.isToricMatrix_blockToricMatrix_of_colSum_eq_one`,
  `WeylAlgebra.isToricMatrix_blockToricMatrix_iff`,
  `WeylAlgebra.blockToricMatrix_mulVec_blockGammaParam`: canonical block-form toric matrices,
  block Gale duals, parameter lifting, and exact toricity criterion.
- `WeylAlgebra.appellBlockMatrix`, `WeylAlgebra.isToricMatrix_blockToricMatrix_appellBlockMatrix`,
  `WeylAlgebra.isGaleDual_blockToricMatrix_appellBlockMatrix`,
  `WeylAlgebra.not_isToricMatrix_blockToricMatrix_zero`: non-degenerate $4 \times 6$ Appell-type
  witness and sharpness counterexample.
-/

public section

namespace WeylAlgebra

/-! ### Toric integer matrices -/

section ToricMatrix

/-- An integer matrix $A \in M_{n \times N}(\mathbb{Z})$ is a *toric matrix* (homogeneous GKZ
configuration) if its columns span $\mathbb{Z}^n$ over $\mathbb{Z}$ (equivalently
`A.mulVecLin` is surjective) and there exists an additive linear form $h : \mathbb{Z}^n \to
\mathbb{Z}$ evaluating to $1$ on every column of $A$. -/
def IsToricMatrix {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ) : Prop :=
  Function.Surjective A.mulVecLin ∧
    ∃ h : (Fin n → ℤ) →+ ℤ, ∀ p : Fin N, h (fun l ↦ A l p) = 1

/-- Definitional equality for `WeylAlgebra.IsToricMatrix`. -/
theorem isToricMatrix_def {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ) :
    IsToricMatrix A =
      (Function.Surjective A.mulVecLin ∧
        ∃ h : (Fin n → ℤ) →+ ℤ, ∀ p : Fin N, h (fun l ↦ A l p) = 1) := by rfl

/-- Characterization of `WeylAlgebra.IsToricMatrix`. -/
@[simp]
theorem isToricMatrix_iff {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ) :
    IsToricMatrix A ↔
      Function.Surjective A.mulVecLin ∧
        ∃ h : (Fin n → ℤ) →+ ℤ, ∀ p : Fin N, h (fun l ↦ A l p) = 1 := by rfl

/-- The columns of a toric matrix $A$ span $\mathbb{Z}^n$: `A.mulVec` is surjective. -/
theorem IsToricMatrix.surjective_mulVec {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    (hA : IsToricMatrix A) : Function.Surjective A.mulVec :=
  hA.1

/-- A toric matrix admits an additive homogeneity form $h : \mathbb{Z}^n \to \mathbb{Z}$ sending
every column of $A$ to $1$. -/
theorem IsToricMatrix.exists_homogeneity_form {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    (hA : IsToricMatrix A) :
    ∃ h : (Fin n → ℤ) →+ ℤ, ∀ p : Fin N, h (fun l ↦ A l p) = 1 :=
  hA.2

private theorem mulVec_eq_sum_zsmul_col {n N : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (l : Fin N → ℤ) :
    A.mulVec l = ∑ p : Fin N, l p • fun i : Fin n ↦ A i p := by
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Every integer relation vector $l \in \mathrm{relationLattice}\,A$ of a toric matrix $A$ has
coordinate sum $\sum_{p} l_p = 0$. -/
theorem sum_eq_zero_of_mem_relationLattice_of_isToricMatrix {n N : ℕ}
    {A : Matrix (Fin n) (Fin N) ℤ} (hA : IsToricMatrix A)
    {l : Fin N → ℤ} (hl : l ∈ relationLattice A) :
    ∑ p : Fin N, l p = 0 := by
  obtain ⟨h, hh⟩ := hA.exists_homogeneity_form
  have hmul : A.mulVec l = 0 := (mem_relationLattice_iff_mulVec A l).mp hl
  have h0 : h (A.mulVec l) = 0 := by rw [hmul, map_zero]
  rw [mulVec_eq_sum_zsmul_col, map_sum] at h0
  simpa only [map_zsmul, hh, smul_eq_mul, mul_one] using h0

/-- Left multiplication by a unimodular matrix $U \in \mathrm{GL}_n(\mathbb{Z})$ preserves
`WeylAlgebra.IsToricMatrix`. -/
theorem IsToricMatrix.units_mul_left {n N : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    (U : (Matrix (Fin n) (Fin n) ℤ)ˣ) (hA : IsToricMatrix A) :
    IsToricMatrix (U.val * A) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hA.surjective_mulVec (U.inv.mulVec y)
    refine ⟨x, ?_⟩
    change (U.val * A).mulVec x = y
    rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_mulVec, U.val_inv, Matrix.one_mulVec]
  · obtain ⟨h, hh⟩ := hA.exists_homogeneity_form
    refine ⟨h.comp U.inv.mulVecLin.toAddMonoidHom, fun p ↦ ?_⟩
    have hcol : U.inv.mulVec (fun l ↦ (U.val * A) l p) = fun l ↦ A l p := by
      have h1 : (fun l ↦ (U.val * A) l p) = (U.val * A).mulVec (Pi.single p 1) := by
        ext l; simp [Matrix.mulVec_single]
      have h2 : (fun l ↦ A l p) = A.mulVec (Pi.single p 1) := by
        ext l; simp [Matrix.mulVec_single]
      rw [h1, h2, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, U.inv_val, Matrix.one_mul]
    rw [AddMonoidHom.comp_apply]
    change h (U.inv.mulVec (fun l ↦ (U.val * A) l p)) = 1
    rw [hcol, hh p]

/-- Left multiplication by $U \in \mathrm{GL}_n(\mathbb{Z})$ leaves `IsToricMatrix` invariant. -/
theorem isToricMatrix_units_mul_left_iff {n N : ℕ} (U : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (A : Matrix (Fin n) (Fin N) ℤ) :
    IsToricMatrix (U.val * A) ↔ IsToricMatrix A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.units_mul_left U⟩
  simpa [← Matrix.mul_assoc, U.inv_val] using h.units_mul_left U⁻¹

end ToricMatrix

/-! ### Gale duality and $\mathrm{GL}$-invariance -/

section GaleDual

/-- An integer matrix $G \in M_{N \times q}(\mathbb{Z})$ is a *Gale dual* of
$A \in M_{n \times N}(\mathbb{Z})$ if $A G = 0$, $G$ has trivial kernel over $\mathbb{Z}$, and
the column $\mathbb{Z}$-span of $G$ equals $\mathrm{relationLattice}\,A = \ker_{\mathbb{Z}}(A)$.
-/
def IsGaleDual {n N q : ℕ} (A : Matrix (Fin n) (Fin N) ℤ) (G : Matrix (Fin N) (Fin q) ℤ) :
    Prop :=
  A * G = 0 ∧ Function.Injective G.mulVecLin ∧
    ∀ l : Fin N → ℤ, l ∈ relationLattice A ↔ ∃ m : Fin q → ℤ, G.mulVec m = l

/-- Definitional equality for `WeylAlgebra.IsGaleDual`. -/
theorem isGaleDual_def {n N q : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (G : Matrix (Fin N) (Fin q) ℤ) :
    IsGaleDual A G =
      (A * G = 0 ∧ Function.Injective G.mulVecLin ∧
        ∀ l : Fin N → ℤ, l ∈ relationLattice A ↔ ∃ m : Fin q → ℤ, G.mulVec m = l) := by rfl

/-- Characterization of `WeylAlgebra.IsGaleDual`. -/
@[simp]
theorem isGaleDual_iff {n N q : ℕ} (A : Matrix (Fin n) (Fin N) ℤ)
    (G : Matrix (Fin N) (Fin q) ℤ) :
    IsGaleDual A G ↔
      A * G = 0 ∧ Function.Injective G.mulVecLin ∧
        ∀ l : Fin N → ℤ, l ∈ relationLattice A ↔ ∃ m : Fin q → ℤ, G.mulVec m = l := by rfl

/-- Orthogonality $A G = 0$ for a Gale-dual pair `(A, G)`. -/
theorem IsGaleDual.mul_eq_zero {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) : A * G = 0 :=
  hG.1

/-- Injectivity of `G.mulVec` for a Gale dual `G` of `A`. -/
theorem IsGaleDual.injective_mulVec {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) : Function.Injective G.mulVec :=
  hG.2.1

/-- Every vector in the image of `G.mulVec` lies in `relationLattice A`. -/
theorem IsGaleDual.mulVec_mem_relationLattice {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) (m : Fin q → ℤ) :
    G.mulVec m ∈ relationLattice A :=
  (hG.2.2 (G.mulVec m)).mpr ⟨m, rfl⟩

/-- Membership in `relationLattice A` characterized by the image of a Gale dual `G`. -/
theorem IsGaleDual.mem_relationLattice_iff {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) (l : Fin N → ℤ) :
    l ∈ relationLattice A ↔ ∃ m : Fin q → ℤ, G.mulVec m = l :=
  hG.2.2 l

/-- If $A$ is toric and $G$ is a Gale dual of $A$, every column of $G$ has coordinate sum $0$. -/
theorem IsGaleDual.sum_col_eq_zero_of_isToricMatrix {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hA : IsToricMatrix A) (hG : IsGaleDual A G) (p : Fin q) :
    ∑ i : Fin N, G i p = 0 := by
  have hmem : (fun i : Fin N ↦ G i p) ∈ relationLattice A := by
    have hcol : (fun i : Fin N ↦ G i p) = G.mulVec (Pi.single p 1) := by
      ext i; simp [Matrix.mulVec_single]
    rw [hcol]
    exact hG.mulVec_mem_relationLattice (Pi.single p 1)
  exact sum_eq_zero_of_mem_relationLattice_of_isToricMatrix hA hmem

private def galeDualToRelationHom {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) :
    (Fin q → ℤ) →+ relationLattice A where
  toFun m := ⟨G.mulVec m, hG.mulVec_mem_relationLattice m⟩
  map_zero' := Subtype.ext (Matrix.mulVec_zero G)
  map_add' m₁ m₂ := Subtype.ext (Matrix.mulVec_add G m₁ m₂)

private theorem galeDualToRelationHom_bijective {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) :
    Function.Bijective (galeDualToRelationHom hG) := by
  refine ⟨fun m₁ m₂ h ↦ hG.injective_mulVec (congrArg Subtype.val h), fun l ↦ ?_⟩
  obtain ⟨m, hm⟩ := (hG.mem_relationLattice_iff l.1).mp l.2
  exact ⟨m, Subtype.ext hm⟩

/-- The canonical additive group isomorphism `(Fin q → ℤ) ≃+ relationLattice A` induced by a
Gale dual `G` of `A`, sending $m \mapsto G m$. -/
noncomputable def IsGaleDual.relationEquiv {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) :
    (Fin q → ℤ) ≃+ relationLattice A :=
  AddEquiv.ofBijective (galeDualToRelationHom hG) (galeDualToRelationHom_bijective hG)

/-- Definitional equality for `WeylAlgebra.IsGaleDual.relationEquiv`. -/
theorem IsGaleDual.relationEquiv_def {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) (m : Fin q → ℤ) :
    hG.relationEquiv m = ⟨G.mulVec m, hG.mulVec_mem_relationLattice m⟩ := by rfl

/-- Underlying vector of `hG.relationEquiv m` is `G.mulVec m`. -/
@[simp, grind =]
theorem IsGaleDual.coe_relationEquiv_apply {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) (m : Fin q → ℤ) :
    (hG.relationEquiv m : Fin N → ℤ) = G.mulVec m := by rfl

/-- Applying `G.mulVec` to `hG.relationEquiv.symm l` recovers the relation vector `l`. -/
@[simp, grind =]
theorem IsGaleDual.relationEquiv_symm_mulVec {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (hG : IsGaleDual A G) (l : relationLattice A) :
    G.mulVec (hG.relationEquiv.symm l) = l := by
  simpa only [coe_relationEquiv_apply] using
    congrArg Subtype.val (hG.relationEquiv.apply_symm_apply l)

/-- Left multiplication by a unimodular matrix $U \in \mathrm{GL}_n(\mathbb{Z})$ leaves
`relationLattice A` unchanged. -/
theorem relationLattice_units_mul {n N : ℕ} (U : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (A : Matrix (Fin n) (Fin N) ℤ) :
    relationLattice (U.val * A) = relationLattice A := by
  ext l
  simp only [mem_relationLattice_iff_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  have h' := congrArg U.inv.mulVec h
  simpa [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, U.inv_val] using h'

/-- Left multiplication of `A` by $U \in \mathrm{GL}_n(\mathbb{Z})$ preserves `IsGaleDual A G`. -/
theorem IsGaleDual.units_mul_left {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (U : (Matrix (Fin n) (Fin n) ℤ)ˣ) (hG : IsGaleDual A G) :
    IsGaleDual (U.val * A) G := by
  refine ⟨?_, hG.2.1, fun l ↦ ?_⟩
  · rw [Matrix.mul_assoc, hG.mul_eq_zero, Matrix.mul_zero]
  · rw [relationLattice_units_mul]
    exact hG.mem_relationLattice_iff l

/-- Left multiplication of `A` by $U \in \mathrm{GL}_n(\mathbb{Z})$ leaves `IsGaleDual`
invariant. -/
theorem isGaleDual_units_mul_left_iff {n N q : ℕ} (U : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (A : Matrix (Fin n) (Fin N) ℤ) (G : Matrix (Fin N) (Fin q) ℤ) :
    IsGaleDual (U.val * A) G ↔ IsGaleDual A G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.units_mul_left U⟩
  simpa [← Matrix.mul_assoc, U.inv_val] using h.units_mul_left U⁻¹

/-- Right multiplication of `G` by $T \in \mathrm{GL}_q(\mathbb{Z})$ preserves `IsGaleDual A G`.
-/
theorem IsGaleDual.mul_units_right {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G : Matrix (Fin N) (Fin q) ℤ} (T : (Matrix (Fin q) (Fin q) ℤ)ˣ) (hG : IsGaleDual A G) :
    IsGaleDual A (G * T.val) := by
  refine ⟨?_, fun m₁ m₂ h ↦ ?_, fun l ↦ ?_⟩
  · rw [← Matrix.mul_assoc, hG.mul_eq_zero, Matrix.zero_mul]
  · change (G * T.val).mulVec m₁ = (G * T.val).mulVec m₂ at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h
    have hT := hG.injective_mulVec h
    have h' := congrArg T.inv.mulVec hT
    simpa [Matrix.mulVec_mulVec, T.inv_val] using h'
  · rw [hG.mem_relationLattice_iff]
    refine ⟨fun ⟨m', hm'⟩ ↦ ⟨T.inv.mulVec m', ?_⟩, fun ⟨m, hm⟩ ↦ ⟨T.val.mulVec m, ?_⟩⟩
    · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, T.val_inv, Matrix.mul_one, hm']
    · rwa [Matrix.mulVec_mulVec]

/-- Right multiplication of `G` by $T \in \mathrm{GL}_q(\mathbb{Z})$ leaves `IsGaleDual`
invariant. -/
theorem isGaleDual_mul_units_right_iff {n N q : ℕ} (T : (Matrix (Fin q) (Fin q) ℤ)ˣ)
    (A : Matrix (Fin n) (Fin N) ℤ) (G : Matrix (Fin N) (Fin q) ℤ) :
    IsGaleDual A (G * T.val) ↔ IsGaleDual A G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_units_right T⟩
  simpa [Matrix.mul_assoc, T.val_inv] using h.mul_units_right T⁻¹

/-- Any two Gale duals $G_1, G_2 \in M_{N \times q}(\mathbb{Z})$ of the same matrix $A$ differ by
right multiplication by a unimodular matrix $T \in \mathrm{GL}_q(\mathbb{Z})$. -/
theorem IsGaleDual.exists_units_mul_eq {n N q : ℕ} {A : Matrix (Fin n) (Fin N) ℤ}
    {G₁ G₂ : Matrix (Fin N) (Fin q) ℤ} (hG₁ : IsGaleDual A G₁) (hG₂ : IsGaleDual A G₂) :
    ∃ T : (Matrix (Fin q) (Fin q) ℤ)ˣ, G₂ * T.val = G₁ := by
  let e : (Fin q → ℤ) ≃+ (Fin q → ℤ) := hG₁.relationEquiv.trans hG₂.relationEquiv.symm
  let eL : (Fin q → ℤ) ≃ₗ[ℤ] (Fin q → ℤ) := e.toIntLinearEquiv
  let Tval : Matrix (Fin q) (Fin q) ℤ := LinearMap.toMatrix' eL.toLinearMap
  let Tinv : Matrix (Fin q) (Fin q) ℤ := LinearMap.toMatrix' eL.symm.toLinearMap
  have hmul₁ : Tval * Tinv = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : eL.toLinearMap.comp eL.symm.toLinearMap = LinearMap.id := by
      ext v i; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  have hmul₂ : Tinv * Tval = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : eL.symm.toLinearMap.comp eL.toLinearMap = LinearMap.id := by
      ext v i; simp
    rw [hcomp, LinearMap.toMatrix'_id]
  refine ⟨⟨Tval, Tinv, hmul₁, hmul₂⟩, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro p
  rw [← Matrix.mulVec_mulVec]
  have hTv : Tval.mulVec (Pi.single p 1) = e (Pi.single p 1) := by
    simpa [Tval, eL] using LinearMap.toMatrix'_mulVec eL.toLinearMap (Pi.single p 1)
  rw [hTv]
  exact hG₂.relationEquiv_symm_mulVec (hG₁.relationEquiv (Pi.single p 1))

end GaleDual

/-! ### Block-form toric matrices, canonical Gale duals, and parameter lifting -/

section BlockForm

/-- The block-form integer matrix $(I_n \mid B) \in M_{n \times (n + q)}(\mathbb{Z})$ associated
to $B \in M_{n \times q}(\mathbb{Z})$. -/
def blockToricMatrix {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    Matrix (Fin n) (Fin (n + q)) ℤ :=
  Matrix.of fun l s ↦
    Fin.addCases (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℤ) l i) (fun p ↦ B l p) s

/-- Definitional equality for `WeylAlgebra.blockToricMatrix`. -/
theorem blockToricMatrix_def {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    blockToricMatrix B =
      Matrix.of fun l s ↦
        Fin.addCases (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℤ) l i) (fun p ↦ B l p) s := by rfl

/-- Left-block entries of `blockToricMatrix B` equal the identity matrix $I_n$. -/
@[simp, grind =]
theorem blockToricMatrix_castAdd {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) (l i : Fin n) :
    blockToricMatrix B l (Fin.castAdd q i) = (1 : Matrix (Fin n) (Fin n) ℤ) l i := by
  simp [blockToricMatrix_def]

/-- Right-block entries of `blockToricMatrix B` equal the entries of $B$. -/
@[simp, grind =]
theorem blockToricMatrix_natAdd {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) (l : Fin n) (p : Fin q) :
    blockToricMatrix B l (Fin.natAdd n p) = B l p := by
  simp [blockToricMatrix_def]

/-- The canonical Gale dual $\begin{pmatrix} -B \\ I_q \end{pmatrix} \in M_{(n+q) \times
q}(\mathbb{Z})$ of `blockToricMatrix B`. -/
def blockGaleDual {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    Matrix (Fin (n + q)) (Fin q) ℤ :=
  Matrix.of fun s p ↦
    Fin.addCases (fun l ↦ -B l p) (fun r ↦ (1 : Matrix (Fin q) (Fin q) ℤ) r p) s

/-- Definitional equality for `WeylAlgebra.blockGaleDual`. -/
theorem blockGaleDual_def {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    blockGaleDual B =
      Matrix.of fun s p ↦
        Fin.addCases (fun l ↦ -B l p) (fun r ↦ (1 : Matrix (Fin q) (Fin q) ℤ) r p) s := by rfl

/-- Upper-block entries of `blockGaleDual B` equal `-B`. -/
@[simp, grind =]
theorem blockGaleDual_castAdd {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) (l : Fin n) (p : Fin q) :
    blockGaleDual B (Fin.castAdd q l) p = -B l p := by
  simp [blockGaleDual_def]

/-- Lower-block entries of `blockGaleDual B` equal the identity matrix $I_q$. -/
@[simp, grind =]
theorem blockGaleDual_natAdd {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) (r p : Fin q) :
    blockGaleDual B (Fin.natAdd n r) p = (1 : Matrix (Fin q) (Fin q) ℤ) r p := by
  simp [blockGaleDual_def]

/-- Zero-padded parameter lift $(\alpha, 0) : \mathrm{Fin}\,(n + q) \to R$ of a parameter vector
$\alpha : \mathrm{Fin}\,n \to R$ over any type `R` with `Zero R`. -/
def blockGammaParam {R : Type*} [Zero R] {n q : ℕ} (α : Fin n → R) : Fin (n + q) → R :=
  Fin.addCases α (fun _ ↦ 0)

/-- Definitional equality for `WeylAlgebra.blockGammaParam`. -/
theorem blockGammaParam_def {R : Type*} [Zero R] {n q : ℕ} (α : Fin n → R) :
    blockGammaParam (q := q) α = Fin.addCases α (fun _ ↦ 0) := by rfl

/-- On the first $n$ coordinates, `blockGammaParam α` returns `α`. -/
@[simp, grind =]
theorem blockGammaParam_castAdd {R : Type*} [Zero R] {n q : ℕ} (α : Fin n → R) (l : Fin n) :
    blockGammaParam (q := q) α (Fin.castAdd q l) = α l := by
  simp [blockGammaParam_def]

/-- On the last $q$ coordinates, `blockGammaParam α` returns `0`. -/
@[simp, grind =]
theorem blockGammaParam_natAdd {R : Type*} [Zero R] {n q : ℕ} (α : Fin n → R) (p : Fin q) :
    blockGammaParam (q := q) α (Fin.natAdd n p) = 0 := by
  simp [blockGammaParam_def]

/-- Matrix-vector product of `blockToricMatrix B` splits into the head coordinate plus `B.mulVec`
on the tail coordinates. -/
theorem blockToricMatrix_mulVec {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (v : Fin (n + q) → ℤ) (l : Fin n) :
    (blockToricMatrix B).mulVec v l =
      v (Fin.castAdd q l) + B.mulVec (fun p ↦ v (Fin.natAdd n p)) l := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.one_apply]

/-- Orthogonality $(I_n \mid B) \begin{pmatrix} -B \\ I_q \end{pmatrix} = 0$. -/
theorem blockToricMatrix_mul_blockGaleDual {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    blockToricMatrix B * blockGaleDual B = 0 := by
  ext l p
  simp [Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply]

/-- Upper block of `(blockGaleDual B).mulVec m` equals `-(B.mulVec m)`. -/
@[simp, grind =]
theorem blockGaleDual_mulVec_castAdd {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (m : Fin q → ℤ) (l : Fin n) :
    (blockGaleDual B).mulVec m (Fin.castAdd q l) = -(B.mulVec m l) := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

/-- Lower block of `(blockGaleDual B).mulVec m` equals `m`. -/
@[simp, grind =]
theorem blockGaleDual_mulVec_natAdd {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (m : Fin q → ℤ) (p : Fin q) :
    (blockGaleDual B).mulVec m (Fin.natAdd n p) = m p := by
  simp [Matrix.mulVec, dotProduct, Matrix.one_apply]

/-- **Canonical block Gale duality**: `blockGaleDual B` is a Gale dual of `blockToricMatrix B`
for every integer matrix $B \in M_{n \times q}(\mathbb{Z})$. -/
theorem isGaleDual_blockToricMatrix_blockGaleDual {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    IsGaleDual (blockToricMatrix B) (blockGaleDual B) := by
  refine ⟨blockToricMatrix_mul_blockGaleDual B, fun m₁ m₂ h ↦ ?_, fun l ↦ ?_⟩
  · ext p
    have hp := congrFun h (Fin.natAdd n p)
    simpa [Matrix.mulVecLin_apply] using hp
  · refine ⟨fun hl ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · refine ⟨fun p ↦ l (Fin.natAdd n p), ?_⟩
      ext s
      refine Fin.addCases (fun i ↦ ?_) (fun p ↦ ?_) s
      · have hi : (blockToricMatrix B).mulVec l i = 0 :=
          congrFun ((mem_relationLattice_iff_mulVec (blockToricMatrix B) l).mp hl) i
        rw [blockToricMatrix_mulVec] at hi
        rw [blockGaleDual_mulVec_castAdd]
        omega
      · rw [blockGaleDual_mulVec_natAdd]
    · rw [mem_relationLattice_iff_mulVec, ← hm, Matrix.mulVec_mulVec,
        blockToricMatrix_mul_blockGaleDual, Matrix.zero_mulVec]

/-- Membership in `relationLattice (blockToricMatrix B)` is equivalent to lying in the image of
`(blockGaleDual B).mulVec`. -/
theorem mem_relationLattice_blockToricMatrix_iff {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ)
    (l : Fin (n + q) → ℤ) :
    l ∈ relationLattice (blockToricMatrix B) ↔ ∃ m : Fin q → ℤ, (blockGaleDual B).mulVec m = l :=
  (isGaleDual_blockToricMatrix_blockGaleDual B).mem_relationLattice_iff l

/-- `blockToricMatrix B` has surjective $\mathbb{Z}$-column map `(blockToricMatrix B).mulVecLin`
for every $B \in M_{n \times q}(\mathbb{Z})$. -/
theorem surjective_mulVec_blockToricMatrix {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    Function.Surjective (blockToricMatrix B).mulVecLin := by
  intro y
  refine ⟨blockGammaParam (q := q) y, ?_⟩
  ext l
  change (blockToricMatrix B).mulVec (blockGammaParam (q := q) y) l = y l
  rw [blockToricMatrix_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- If every column of $B \in M_{n \times q}(\mathbb{Z})$ sums to $1$, then `blockToricMatrix B`
is a toric matrix. -/
theorem isToricMatrix_blockToricMatrix_of_colSum_eq_one {n q : ℕ}
    {B : Matrix (Fin n) (Fin q) ℤ} (hB : ∀ p : Fin q, ∑ l : Fin n, B l p = 1) :
    IsToricMatrix (blockToricMatrix B) := by
  refine ⟨surjective_mulVec_blockToricMatrix B, ?_⟩
  refine ⟨{ toFun := fun v ↦ ∑ l : Fin n, v l
            map_zero' := by simp
            map_add' := fun u v ↦ by simp [Finset.sum_add_distrib] }, fun s ↦ ?_⟩
  refine Fin.addCases (fun i ↦ ?_) (fun p ↦ ?_) s
  · simp [Matrix.one_apply]
  · simpa using hB p

/-- Exact toricity criterion for `blockToricMatrix B`: `(I_n | B)` is a toric matrix if and only
if every column of $B$ sums to $1$. -/
theorem isToricMatrix_blockToricMatrix_iff {n q : ℕ} (B : Matrix (Fin n) (Fin q) ℤ) :
    IsToricMatrix (blockToricMatrix B) ↔ ∀ p : Fin q, ∑ l : Fin n, B l p = 1 := by
  refine ⟨fun hA p ↦ ?_, isToricMatrix_blockToricMatrix_of_colSum_eq_one⟩
  obtain ⟨h, hh⟩ := hA.exists_homogeneity_form
  have hsingle : ∀ i : Fin n, h (Pi.single i 1) = 1 := by
    intro i
    have hcol : (fun l : Fin n ↦ blockToricMatrix B l (Fin.castAdd q i)) = Pi.single i 1 := by
      ext l
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    have hi := hh (Fin.castAdd q i)
    rwa [hcol] at hi
  have hsum : ∀ v : Fin n → ℤ, h v = ∑ i : Fin n, v i := by
    intro v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℤ) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_zsmul, hsingle, smul_eq_mul, mul_one]
  have hp := hh (Fin.natAdd n p)
  rw [hsum] at hp
  simpa using hp

/-- Over any commutative ring `R`, the block toric matrix `(I_n | B)` maps the zero-padded
parameter lift `blockGammaParam α` back to `α`. -/
theorem blockToricMatrix_mulVec_blockGammaParam {R : Type*} [CommRing R] {n q : ℕ}
    (B : Matrix (Fin n) (Fin q) ℤ) (α : Fin n → R) (l : Fin n) :
    ∑ s : Fin (n + q), ((blockToricMatrix B l s : ℤ) : R) * blockGammaParam α s = α l := by
  rw [Fin.sum_univ_add]
  simp [Matrix.one_apply]

end BlockForm

/-! ### Non-degenerate witness and sharpness counterexample -/

section Witnesses

/-- Non-degenerate $4 \times 2$ Appell-type block matrix whose two columns each sum to $1$,
giving a rank-$4$, codimension-$2$ GKZ toric configuration in $\mathbb{Z}^4$. -/
def appellBlockMatrix : Matrix (Fin 4) (Fin 2) ℤ :=
  Matrix.of ![![1, 1], ![1, 0], ![0, 1], ![-1, -1]]

/-- Definitional equality for `WeylAlgebra.appellBlockMatrix`. -/
theorem appellBlockMatrix_def :
    appellBlockMatrix = Matrix.of ![![1, 1], ![1, 0], ![0, 1], ![-1, -1]] := by rfl

/-- The $4 \times 6$ Appell-type block matrix `blockToricMatrix appellBlockMatrix` is a toric
matrix. -/
theorem isToricMatrix_blockToricMatrix_appellBlockMatrix :
    IsToricMatrix (blockToricMatrix appellBlockMatrix) := by
  refine isToricMatrix_blockToricMatrix_of_colSum_eq_one fun p ↦ ?_
  fin_cases p <;> simp [appellBlockMatrix_def, Fin.sum_univ_four]

/-- The $6 \times 2$ matrix `blockGaleDual appellBlockMatrix` is a Gale dual of
`blockToricMatrix appellBlockMatrix`. -/
theorem isGaleDual_blockToricMatrix_appellBlockMatrix :
    IsGaleDual (blockToricMatrix appellBlockMatrix) (blockGaleDual appellBlockMatrix) :=
  isGaleDual_blockToricMatrix_blockGaleDual appellBlockMatrix

/-- Sharpness witness: the $2 \times 3$ block matrix `blockToricMatrix (0 : Matrix (Fin 2)
(Fin 1) ℤ)` is not toric because its third column sums to $0 \neq 1$. -/
theorem not_isToricMatrix_blockToricMatrix_zero :
    ¬ IsToricMatrix (blockToricMatrix (0 : Matrix (Fin 2) (Fin 1) ℤ)) := by
  rw [isToricMatrix_blockToricMatrix_iff]
  intro h
  have h0 := h 0
  simp at h0

end Witnesses

end WeylAlgebra
