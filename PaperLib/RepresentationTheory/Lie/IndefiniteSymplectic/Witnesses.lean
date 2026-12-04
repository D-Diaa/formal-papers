module

public import PaperLib.RepresentationTheory.Lie.IndefiniteSymplectic.Roots

/-!
# Hyperbolic Witnesses in $Sp(1, 1)$ and Compact Boundary Cases

This module provides concrete noncompactness and Killing-form witnesses for $\mathrm{Sp}(1, 1)$
and verifies the compact collapse at the boundary cases $q = 0$ and $p = 0$.

## Main declarations

- `PaperLib.LieAlgebra.IndefiniteSymplectic.hyperbolicBoost`,
  `PaperLib.LieAlgebra.IndefiniteSymplectic.hyperbolicBoostFiveThirds`: explicit hyperbolic boost
  elements in `indefiniteSymplecticGroup 1 1` outside `compactSubgroup 1 1`.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.not_isCompact_indefiniteSymplecticGroup_one_one`:
  non-compactness of $\mathrm{Sp}(1, 1)$.
- `PaperLib.LieAlgebra.IndefiniteSymplectic.hyperbolicGen`: explicit nonzero element of
  `indefiniteSp 1 1 ∩ noncompactSubmodule 1 1` with strictly negative
  `(killingForm ℂ _ X (cartanInvolution 1 1 X)).re`.
- `indefiniteSymplecticGroup_zero_right`, `compactSubgroup_zero_right`,
  `isCompact_indefiniteSymplecticGroup_zero_right`, `cartanInvolution_zero_right`,
  `compactSubalgebra_zero_right`, `noncompactSubmodule_zero_right` and the corresponding
  `*_zero_left` boundary theorems.
-/

public section

namespace PaperLib.LieAlgebra.IndefiniteSymplectic

open Matrix LieAlgebra.Symplectic

private abbrev glMatrix {p q : ℕ} (g : TauCeti.GLSymplectic (Fin p ⊕ Fin q) ℂ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ :=
  ((g : GL ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ) :
    Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q))
      ((Fin p ⊕ Fin q) ⊕ (Fin p ⊕ Fin q)) ℂ)

private def finOneBlock (x : ℂ) : Matrix (Fin 1) (Fin 1) ℂ :=
  fun _ _ ↦ x

private lemma finOneBlock_mul (x y : ℂ) :
    finOneBlock x * finOneBlock y = finOneBlock (x * y) := by
  ext i j; simp [finOneBlock, Matrix.mul_apply]

private lemma finOneBlock_add (x y : ℂ) :
    finOneBlock x + finOneBlock y = finOneBlock (x + y) := rfl

private lemma finOneBlock_neg (x : ℂ) : -finOneBlock x = finOneBlock (-x) := rfl

private lemma finOneBlock_one : finOneBlock 1 = 1 := by
  ext i j; simp [finOneBlock, Matrix.one_apply, Fin.eq_zero i, Fin.eq_zero j]

private lemma finOneBlock_zero : finOneBlock 0 = 0 := rfl

private lemma finOneBlock_transpose (x : ℂ) : (finOneBlock x)ᵀ = finOneBlock x := rfl

private lemma finOneBlock_conjTranspose (x : ℝ) :
    (finOneBlock (x : ℂ))ᴴ = finOneBlock (x : ℂ) := by
  ext i j; simp [finOneBlock]

private def boostBlockPlus (c s : ℂ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  fromBlocks (finOneBlock c) (finOneBlock s) (finOneBlock s) (finOneBlock c)

private def boostBlockMinus (c s : ℂ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
  fromBlocks (finOneBlock c) (finOneBlock (-s)) (finOneBlock (-s)) (finOneBlock c)

private lemma boostBlockPlus_mul_minus {c s : ℂ} (h : c ^ 2 - s ^ 2 = 1) :
    boostBlockPlus c s * boostBlockMinus c s = 1 := by
  rw [boostBlockPlus, boostBlockMinus, Matrix.fromBlocks_multiply]
  simp only [finOneBlock_mul, finOneBlock_add]
  have h1 : finOneBlock (c * c + s * -s) = 1 := by
    rw [show c * c + s * -s = c ^ 2 - s ^ 2 by ring, h, finOneBlock_one]
  have h2 : finOneBlock (c * -s + s * c) = 0 := by
    rw [show c * -s + s * c = 0 by ring, finOneBlock_zero]
  have h3 : finOneBlock (s * c + c * -s) = 0 := by
    rw [show s * c + c * -s = 0 by ring, finOneBlock_zero]
  have h4 : finOneBlock (s * -s + c * c) = 1 := by
    rw [show s * -s + c * c = c ^ 2 - s ^ 2 by ring, h, finOneBlock_one]
  rw [h1, h2, h3, h4, Matrix.fromBlocks_one]

private lemma boostBlockMinus_mul_plus {c s : ℂ} (h : c ^ 2 - s ^ 2 = 1) :
    boostBlockMinus c s * boostBlockPlus c s = 1 := by
  rw [boostBlockPlus, boostBlockMinus, Matrix.fromBlocks_multiply]
  simp only [finOneBlock_mul, finOneBlock_add]
  have h1 : finOneBlock (c * c + -s * s) = 1 := by
    rw [show c * c + -s * s = c ^ 2 - s ^ 2 by ring, h, finOneBlock_one]
  have h2 : finOneBlock (c * s + -s * c) = 0 := by
    rw [show c * s + -s * c = 0 by ring, finOneBlock_zero]
  have h3 : finOneBlock (-s * c + c * s) = 0 := by
    rw [show -s * c + c * s = 0 by ring, finOneBlock_zero]
  have h4 : finOneBlock (-s * s + c * c) = 1 := by
    rw [show -s * s + c * c = c ^ 2 - s ^ 2 by ring, h, finOneBlock_one]
  rw [h1, h2, h3, h4, Matrix.fromBlocks_one]

private lemma boostBlockPlus_transpose (c s : ℂ) :
    (boostBlockPlus c s)ᵀ = boostBlockPlus c s := by
  rw [boostBlockPlus, Matrix.fromBlocks_transpose, finOneBlock_transpose, finOneBlock_transpose]

private lemma boostBlockMinus_transpose (c s : ℂ) :
    (boostBlockMinus c s)ᵀ = boostBlockMinus c s := by
  rw [boostBlockMinus, Matrix.fromBlocks_transpose, finOneBlock_transpose, finOneBlock_transpose]

private lemma boostBlockPlus_conjTranspose (c s : ℝ) :
    (boostBlockPlus (c : ℂ) (s : ℂ))ᴴ = boostBlockPlus c s := by
  rw [boostBlockPlus, Matrix.fromBlocks_conjTranspose, finOneBlock_conjTranspose,
    finOneBlock_conjTranspose]

private lemma boostBlockMinus_conjTranspose (c s : ℝ) :
    (boostBlockMinus (c : ℂ) (s : ℂ))ᴴ = boostBlockMinus c s := by
  rw [boostBlockMinus, Matrix.fromBlocks_conjTranspose]
  simp only [← Complex.ofReal_neg, finOneBlock_conjTranspose]

/-- Explicit hyperbolic boost element in `indefiniteSymplecticGroup 1 1` parameterized by
`r : ℝ` (`r ≠ 0`), with `cosh`-like entry `(r + r⁻¹) / 2` and `sinh`-like entry `(r - r⁻¹) / 2`. -/
noncomputable def hyperbolicBoost (r : ℝ) (hr : r ≠ 0) : indefiniteSymplecticGroup 1 1 :=
  let c : ℝ := (r + r⁻¹) / 2
  let s : ℝ := (r - r⁻¹) / 2
  have hcs : (c : ℂ) ^ 2 - (s : ℂ) ^ 2 = 1 := by
    have hreal : c ^ 2 - s ^ 2 = 1 := by dsimp [c, s]; field_simp; ring
    exact_mod_cast hreal
  let M : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℂ :=
    fromBlocks (boostBlockPlus c s) 0 0 (boostBlockMinus c s)
  let MInv : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℂ :=
    fromBlocks (boostBlockMinus c s) 0 0 (boostBlockPlus c s)
  have hM_inv : M * MInv = 1 := by
    dsimp [M, MInv]; rw [Matrix.fromBlocks_multiply]
    simp [boostBlockPlus_mul_minus hcs, boostBlockMinus_mul_plus hcs]
  have hInv_M : MInv * M = 1 := by
    dsimp [M, MInv]; rw [Matrix.fromBlocks_multiply]
    simp [boostBlockPlus_mul_minus hcs, boostBlockMinus_mul_plus hcs]
  have hSp : M ∈ Matrix.symplecticGroup (Fin 1 ⊕ Fin 1) ℂ := by
    rw [SymplecticGroup.mem_iff]; dsimp [M]
    rw [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [boostBlockPlus_transpose, boostBlockMinus_transpose,
      boostBlockPlus_mul_minus hcs, boostBlockMinus_mul_plus hcs]
  let gSp : TauCeti.GLSymplectic (Fin 1 ⊕ Fin 1) ℂ :=
    ⟨⟨M, MInv, hM_inv, hInv_M⟩, TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mpr hSp⟩
  have hsig : signatureMatrix 1 1 =
      fromBlocks (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (-1)) 0 0
        (fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (-1)) := by
    ext a b
    rcases a with (i | i) | (i | i) <;> rcases b with (j | j) | (j | j) <;>
      simp [Fin.eq_zero i, Fin.eq_zero j]
  have hB₁ : boostBlockPlus (c : ℂ) s * fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (-1) *
      boostBlockPlus c s = fromBlocks 1 0 0 (-1) := by
    rw [boostBlockPlus, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, ← finOneBlock_one,
      finOneBlock_mul, finOneBlock_neg, finOneBlock_add]
    have ha : finOneBlock (↑c * 1 * ↑c + ↑s * -1 * ↑s) = finOneBlock 1 := by
      congr 1; linear_combination hcs
    have hb : finOneBlock (↑c * 1 * ↑s + ↑s * -1 * ↑c) = 0 := by
      rw [show (c : ℂ) * 1 * s + s * -1 * c = 0 by ring, finOneBlock_zero]
    have hc : finOneBlock (↑s * 1 * ↑c + ↑c * -1 * ↑s) = 0 := by
      rw [show (s : ℂ) * 1 * c + c * -1 * s = 0 by ring, finOneBlock_zero]
    have hd : finOneBlock (↑s * 1 * ↑s + ↑c * -1 * ↑c) = finOneBlock (-1) := by
      congr 1; linear_combination -hcs
    rw [ha, hb, hc, hd]
  have hB₂ : boostBlockMinus (c : ℂ) s * fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 (-1) *
      boostBlockMinus c s = fromBlocks 1 0 0 (-1) := by
    rw [boostBlockMinus, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, zero_add, ← finOneBlock_one,
      finOneBlock_mul, finOneBlock_neg, finOneBlock_add]
    have ha : finOneBlock (↑c * 1 * ↑c + -↑s * -1 * -↑s) = finOneBlock 1 := by
      congr 1; linear_combination hcs
    have hb : finOneBlock (↑c * 1 * -↑s + -↑s * -1 * ↑c) = 0 := by
      rw [show (c : ℂ) * 1 * -s + -s * -1 * c = 0 by ring, finOneBlock_zero]
    have hc : finOneBlock (-↑s * 1 * ↑c + ↑c * -1 * -↑s) = 0 := by
      rw [show (-s : ℂ) * 1 * c + c * -1 * -s = 0 by ring, finOneBlock_zero]
    have hd : finOneBlock (-↑s * 1 * -↑s + ↑c * -1 * ↑c) = finOneBlock (-1) := by
      congr 1; linear_combination -hcs
    rw [ha, hb, hc, hd]
  have hgI : gSp ∈ indefiniteSymplecticGroup 1 1 := by
    rw [mem_indefiniteSymplecticGroup_iff]
    change Mᴴ * signatureMatrix 1 1 * M = signatureMatrix 1 1
    dsimp [M]
    rw [Matrix.fromBlocks_conjTranspose, boostBlockPlus_conjTranspose,
      boostBlockMinus_conjTranspose, hsig, Matrix.fromBlocks_multiply,
      Matrix.fromBlocks_multiply]
    simp [hB₁, hB₂]
  ⟨gSp, hgI⟩

private theorem coe_hyperbolicBoost (r : ℝ) (hr : r ≠ 0) :
    glMatrix (hyperbolicBoost r hr).1 =
      fromBlocks (boostBlockPlus ((r + r⁻¹) / 2 : ℝ) ((r - r⁻¹) / 2 : ℝ)) 0 0
        (boostBlockMinus ((r + r⁻¹) / 2 : ℝ) ((r - r⁻¹) / 2 : ℝ)) := by
  rfl

/-- The `(inl (inl 0), inl (inl 0))` matrix entry of `hyperbolicBoost r hr` is `(r + r⁻¹) / 2`. -/
@[simp]
theorem hyperbolicBoost_entry (r : ℝ) (hr : r ≠ 0) :
    (((hyperbolicBoost r hr : TauCeti.GLSymplectic (Fin 1 ⊕ Fin 1) ℂ) :
      GL ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℂ) :
      Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
        ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℂ) (.inl (.inl 0)) (.inl (.inl 0)) =
      (((r + r⁻¹) / 2 : ℝ) : ℂ) := by
  rfl

/-- Concrete rational witness `hyperbolicBoost 3` with entries `5/3` and `4/3` lying in
`indefiniteSymplecticGroup 1 1` outside `compactSubgroup 1 1`. -/
noncomputable def hyperbolicBoostFiveThirds : indefiniteSymplecticGroup 1 1 :=
  hyperbolicBoost 3 (by norm_num)

/-- Whenever `r ∉ {0, 1, -1}`, the hyperbolic boost `hyperbolicBoost r hr` lies outside
`compactSubgroup 1 1`. -/
theorem hyperbolicBoost_not_mem_compactSubgroup {r : ℝ} (hr : r ≠ 0)
    (hr1 : r ≠ 1) (hrneg : r ≠ -1) :
    hyperbolicBoost r hr ∉ compactSubgroup 1 1 := by
  intro hmem
  rw [mem_compactSubgroup_iff, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    Matrix.mem_unitaryGroup_iff'] at hmem
  have hcol := congrFun (congrFun hmem (.inl (.inl 0))) (.inl (.inl 0))
  rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply_eq] at hcol
  have hsum : ∑ b : (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1),
      (glMatrix (hyperbolicBoost r hr).1)ᴴ (.inl (.inl 0)) b *
        glMatrix (hyperbolicBoost r hr).1 b (.inl (.inl 0)) =
      ((((r + r⁻¹) / 2) ^ 2 + ((r - r⁻¹) / 2) ^ 2 : ℝ) : ℂ) := by
    rw [coe_hyperbolicBoost, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [boostBlockPlus, finOneBlock]
    ring
  rw [hsum] at hcol
  have hre := congrArg Complex.re hcol
  simp only [Complex.ofReal_re, Complex.one_re] at hre
  have hsq : ((r - r⁻¹) / 2) ^ 2 = 0 := by
    have : ((r + r⁻¹) / 2) ^ 2 - ((r - r⁻¹) / 2) ^ 2 = 1 := by field_simp; ring
    linarith
  have hdiff : r = r⁻¹ := sub_eq_zero.mp (by linarith [sq_eq_zero_iff.mp hsq])
  have hr2 : r ^ 2 = 1 := by
    calc r ^ 2 = r * r := sq r
      _ = r * r⁻¹ := by rw [← hdiff]
      _ = 1 := mul_inv_cancel₀ hr
  rcases sq_eq_one_iff.mp hr2 with rfl | rfl
  · exact hr1 rfl
  · exact hrneg rfl

/-- The concrete witness `hyperbolicBoostFiveThirds` lies outside `compactSubgroup 1 1`. -/
theorem hyperbolicBoostFiveThirds_not_mem_compactSubgroup :
    hyperbolicBoostFiveThirds ∉ compactSubgroup 1 1 :=
  hyperbolicBoost_not_mem_compactSubgroup (by norm_num) (by norm_num) (by norm_num)

/-- $\mathrm{Sp}(1, 1)$ is non-compact: its matrix entries are unbounded. -/
theorem not_isCompact_indefiniteSymplecticGroup_one_one :
    ¬ IsCompact ((indefiniteSymplecticGroup 1 1 :
      Subgroup (TauCeti.GLSymplectic (Fin 1 ⊕ Fin 1) ℂ)) :
      Set (TauCeti.GLSymplectic (Fin 1 ⊕ Fin 1) ℂ)) := by
  intro hc
  let i₀ : (Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1) := .inl (.inl 0)
  let proj : TauCeti.GLSymplectic (Fin 1 ⊕ Fin 1) ℂ → ℝ :=
    fun g ↦ (glMatrix g i₀ i₀).re
  have hmat : Continuous (glMatrix (p := 1) (q := 1)) :=
    Units.continuous_val.comp continuous_subtype_val
  have hcont : Continuous proj :=
    Complex.continuous_re.comp
      ((continuous_apply i₀).comp ((continuous_apply i₀).comp hmat))
  have hbdd : BddAbove (proj '' (indefiniteSymplecticGroup 1 1 :
      Set (TauCeti.GLSymplectic (Fin 1 ⊕ Fin 1) ℂ))) :=
    (hc.image hcont).bddAbove
  obtain ⟨B, hB⟩ := hbdd
  let r : ℝ := 2 * (max B 0 + 1)
  have hr : r ≠ 0 := by positivity
  have hmem : proj (hyperbolicBoost r hr).1 ∈
      proj '' (indefiniteSymplecticGroup 1 1 :
        Set (TauCeti.GLSymplectic (Fin 1 ⊕ Fin 1) ℂ)) :=
    ⟨(hyperbolicBoost r hr).1, (hyperbolicBoost r hr).2, rfl⟩
  have hle : proj (hyperbolicBoost r hr).1 ≤ B := hB hmem
  have hval : proj (hyperbolicBoost r hr).1 = (r + r⁻¹) / 2 := by
    change (glMatrix (hyperbolicBoost r hr).1 (.inl (.inl 0)) (.inl (.inl 0))).re = _
    rw [coe_hyperbolicBoost]
    simp [boostBlockPlus, finOneBlock]
  rw [hval] at hle
  have hpos : 0 < r⁻¹ := inv_pos.mpr (by positivity)
  have hgt : B < (r + r⁻¹) / 2 := by dsimp [r]; linarith [le_max_left B 0]
  linarith

/-- Explicit nonzero element in `indefiniteSp 1 1 ∩ noncompactSubmodule 1 1` exhibiting positive
definiteness of `-κ(X, θ X)`. -/
noncomputable def hyperbolicGen : LieAlgebra.Symplectic.sp (Fin 1 ⊕ Fin 1) ℂ :=
  TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 1 ⊕ Fin 1) ℂ (.inl (.inl 0, .inr 0)) +
    TauCeti.LieAlgebra.Symplectic.rootEntryBasis (Fin 1 ⊕ Fin 1) ℂ (.inl (.inr 0, .inl 0))

/-- The hyperbolic witness `hyperbolicGen` lies in the real form `indefiniteSp 1 1`. -/
theorem hyperbolicGen_mem_indefiniteSp : hyperbolicGen ∈ indefiniteSp 1 1 := by
  rw [mem_indefiniteSp_iff]
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply]
  rcases a with (i | j) | (i | j) <;> rcases b with (k | l) | (k | l) <;>
    simp [hyperbolicGen, TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl,
      Matrix.single_apply, signatureMatrix_apply, Fin.eq_zero]

/-- The hyperbolic witness `hyperbolicGen` lies in the noncompact Cartan eigenspace
`noncompactSubmodule 1 1`. -/
theorem hyperbolicGen_mem_noncompactSubmodule : hyperbolicGen ∈ noncompactSubmodule 1 1 := by
  rw [mem_noncompactSubmodule_iff]
  dsimp only [hyperbolicGen]
  rw [map_add, cartanInvolution_rootEntryBasis_inl, cartanInvolution_rootEntryBasis_inl]
  simp [blockSign_inl, blockSign_inr]
  abel

/-- The hyperbolic witness `hyperbolicGen` is nonzero. -/
theorem hyperbolicGen_ne_zero : hyperbolicGen ≠ 0 := by
  intro h
  have h0 := congrArg (fun X : LieAlgebra.Symplectic.sp (Fin 1 ⊕ Fin 1) ℂ ↦
    (X : Matrix ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1))
      ((Fin 1 ⊕ Fin 1) ⊕ (Fin 1 ⊕ Fin 1)) ℂ) (.inl (.inl 0)) (.inl (.inr 0))) h
  simp [hyperbolicGen, TauCeti.LieAlgebra.Symplectic.val_rootEntryBasis_inl] at h0

/-- The Cartan-twisted Killing form evaluates to a negative real part on `hyperbolicGen`. -/
theorem killingForm_cartanInvolution_hyperbolicGen_neg :
    (killingForm ℂ (LieAlgebra.Symplectic.sp (Fin 1 ⊕ Fin 1) ℂ) hyperbolicGen
      (cartanInvolution 1 1 hyperbolicGen)).re < 0 :=
  killingForm_cartanInvolution_self_neg hyperbolicGen_mem_indefiniteSp hyperbolicGen_ne_zero

/-! ### Degenerate boundary cases `q = 0` and `p = 0` -/

/-- At `q = 0`, `indefiniteSymplecticGroup p 0` coincides with the unitary symplectic group. -/
theorem indefiniteSymplecticGroup_zero_right (p : ℕ)
    (g : TauCeti.GLSymplectic (Fin p ⊕ Fin 0) ℂ) :
    g ∈ indefiniteSymplecticGroup p 0 ↔
      (g : GL ((Fin p ⊕ Fin 0) ⊕ (Fin p ⊕ Fin 0)) ℂ) ∈
        unitarySubgroup (GL ((Fin p ⊕ Fin 0) ⊕ (Fin p ⊕ Fin 0)) ℂ) := by
  rw [mem_indefiniteSymplecticGroup_iff, signatureMatrix_zero_right, Matrix.mul_one,
    TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup, Matrix.mem_unitaryGroup_iff',
    Matrix.star_eq_conjTranspose]

/-- At `q = 0`, `compactSubgroup p 0` is the whole group `indefiniteSymplecticGroup p 0`. -/
theorem compactSubgroup_zero_right (p : ℕ) : compactSubgroup p 0 = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_compactSubgroup_iff, ← indefiniteSymplecticGroup_zero_right]
  exact g.2

/-- At `q = 0`, `indefiniteSymplecticGroup p 0` is compact. -/
theorem isCompact_indefiniteSymplecticGroup_zero_right (p : ℕ) :
    IsCompact ((indefiniteSymplecticGroup p 0 :
      Subgroup (TauCeti.GLSymplectic (Fin p ⊕ Fin 0) ℂ)) :
      Set (TauCeti.GLSymplectic (Fin p ⊕ Fin 0) ℂ)) := by
  have hc := isCompact_compactSubgroup p 0
  rw [compactSubgroup_zero_right, Subgroup.coe_top] at hc
  have himg := hc.image continuous_subtype_val
  rwa [Set.image_univ, Subtype.range_coe] at himg

/-- At `q = 0`, `cartanInvolution p 0` is the identity automorphism. -/
theorem cartanInvolution_zero_right (p : ℕ) : cartanInvolution p 0 = LieEquiv.refl := by
  ext X a b
  simp [coe_cartanInvolution, signatureMatrix_zero_right]

/-- At `q = 0`, `compactSubalgebra p 0` equals the entire Lie algebra. -/
theorem compactSubalgebra_zero_right (p : ℕ) : compactSubalgebra p 0 = ⊤ := by
  ext X
  simp [mem_compactSubalgebra_iff, cartanInvolution_zero_right]

/-- At `q = 0`, the noncompact Cartan eigenspace `noncompactSubmodule p 0` vanishes. -/
theorem noncompactSubmodule_zero_right (p : ℕ) : noncompactSubmodule p 0 = ⊥ := by
  ext X
  simp only [mem_noncompactSubmodule_iff, cartanInvolution_zero_right, LieEquiv.refl_apply,
    Submodule.mem_bot]
  constructor
  · intro h
    have h2 : (2 : ℂ) • X = 0 := by
      rw [two_smul]
      nth_rw 2 [h]
      exact add_neg_cancel X
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro rfl
    simp

/-- At `p = 0`, `indefiniteSymplecticGroup 0 q` coincides with the unitary symplectic group. -/
theorem indefiniteSymplecticGroup_zero_left (q : ℕ)
    (g : TauCeti.GLSymplectic (Fin 0 ⊕ Fin q) ℂ) :
    g ∈ indefiniteSymplecticGroup 0 q ↔
      (g : GL ((Fin 0 ⊕ Fin q) ⊕ (Fin 0 ⊕ Fin q)) ℂ) ∈
        unitarySubgroup (GL ((Fin 0 ⊕ Fin q) ⊕ (Fin 0 ⊕ Fin q)) ℂ) := by
  rw [mem_indefiniteSymplecticGroup_iff, signatureMatrix_zero_left, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_inj, TauCeti.mem_unitarySubgroup_GL_iff_mem_unitaryGroup,
    Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]

/-- At `p = 0`, `compactSubgroup 0 q` is the whole group `indefiniteSymplecticGroup 0 q`. -/
theorem compactSubgroup_zero_left (q : ℕ) : compactSubgroup 0 q = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [mem_compactSubgroup_iff, ← indefiniteSymplecticGroup_zero_left]
  exact g.2

/-- At `p = 0`, `indefiniteSymplecticGroup 0 q` is compact. -/
theorem isCompact_indefiniteSymplecticGroup_zero_left (q : ℕ) :
    IsCompact ((indefiniteSymplecticGroup 0 q :
      Subgroup (TauCeti.GLSymplectic (Fin 0 ⊕ Fin q) ℂ)) :
      Set (TauCeti.GLSymplectic (Fin 0 ⊕ Fin q) ℂ)) := by
  have hc := isCompact_compactSubgroup 0 q
  rw [compactSubgroup_zero_left, Subgroup.coe_top] at hc
  have himg := hc.image continuous_subtype_val
  rwa [Set.image_univ, Subtype.range_coe] at himg

/-- At `p = 0`, `cartanInvolution 0 q` is the identity automorphism. -/
theorem cartanInvolution_zero_left (q : ℕ) : cartanInvolution 0 q = LieEquiv.refl := by
  ext X a b
  simp [coe_cartanInvolution, signatureMatrix_zero_left]

/-- At `p = 0`, `compactSubalgebra 0 q` equals the entire Lie algebra. -/
theorem compactSubalgebra_zero_left (q : ℕ) : compactSubalgebra 0 q = ⊤ := by
  ext X
  simp [mem_compactSubalgebra_iff, cartanInvolution_zero_left]

/-- At `p = 0`, the noncompact Cartan eigenspace `noncompactSubmodule 0 q` vanishes. -/
theorem noncompactSubmodule_zero_left (q : ℕ) : noncompactSubmodule 0 q = ⊥ := by
  ext X
  simp only [mem_noncompactSubmodule_iff, cartanInvolution_zero_left, LieEquiv.refl_apply,
    Submodule.mem_bot]
  constructor
  · intro h
    have h2 : (2 : ℂ) • X = 0 := by
      rw [two_smul]
      nth_rw 2 [h]
      exact add_neg_cancel X
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro rfl
    simp

end PaperLib.LieAlgebra.IndefiniteSymplectic
