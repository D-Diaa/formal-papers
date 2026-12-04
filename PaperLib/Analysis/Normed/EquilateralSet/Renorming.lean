module

public import PaperLib.Analysis.Normed.EquilateralSet.Basic
public import TauCeti.Analysis.Normed.Group.CompatibleNorm

import PaperLib.Analysis.Normed.EquilateralSet.MazurBasicSequence

/-!
# Mercourakis--Vassiliadis Renorming and Infinite Equilateral Sets

Given a sequence of uniformly bounded continuous linear functionals `(f_n)_{n ∈ ℕ}` on a normed
space `E` over `𝕜 ∈ {ℝ, ℂ}`, the functional
$$\|x\|_{\mathrm{ren}} := \max\Bigl(\frac{1}{2}\|x\|,\, \sup_{n \in \mathbb{N}} \|f_n(x)\|\Bigr)$$
defines an equivalent `𝕜`-norm on `E` (`PaperLib.NormedSpace.supDualNormVal`,
`PaperLib.NormedSpace.supDualAddGroupNorm`). Wrapping `E` in the type synonym
`PaperLib.NormedSpace.SupDualRenorm E f hbd` via `AddGroupNorm.toNormedAddCommGroupOfUniformity`
installs this equivalent norm while preserving the uniformity and topology of `E` definitionally,
so `CompleteSpace` transfers directly from `E` and the identity map gives a bi-Lipschitz
continuous linear equivalence `PaperLib.NormedSpace.SupDualRenorm.toOriginal` onto `E`.

Combining this renorming with the bounded biorthogonal system constructed in
`PaperLib.NormedSpace.exists_bounded_biorthogonal_nat` yields a proof under standard Lean axioms of
Mercourakis--Vassiliadis (2014, Theorem 1): every infinite-dimensional normed (or Banach) space
admits an equivalent norm containing an infinite `1`-equilateral set
(`PaperLib.NormedSpace.exists_equivNorm_infinite_equilateral`,
`PaperLib.NormedSpace.exists_continuousLinearEquiv_isEquilateralFamily`). Conversely,
finite-dimensional normed spaces admit no infinite equilateral family
(`PaperLib.Metric.not_exists_isEquilateralFamily_nat_of_finiteDimensional`).

## Main definitions

- `PaperLib.NormedSpace.supDualNormVal`, `PaperLib.NormedSpace.supDualAddGroupNorm`: the
  equivalent norm associated to a uniformly bounded sequence of continuous linear functionals.
- `PaperLib.NormedSpace.SupDualRenorm`, `PaperLib.NormedSpace.SupDualRenorm.ofOriginal`,
  `PaperLib.NormedSpace.SupDualRenorm.val`, `PaperLib.NormedSpace.SupDualRenorm.toOriginal`:
  type synonym carrying the compatible `NormedAddCommGroup`, `NormedSpace 𝕜`, and
  `CompleteSpace` instances, together with the bi-Lipschitz `ContinuousLinearEquiv` back to `E`.

## Main results

- `PaperLib.NormedSpace.uniformity_supDualAddGroupNorm`: equality of the renormed uniformity and
  the original uniformity on `E`.
- `PaperLib.NormedSpace.SupDualRenorm.isEquilateralFamily_of_biorthogonal`: construction of an
  infinite `1`-equilateral sequence in `PaperLib.NormedSpace.SupDualRenorm` from a bounded
  biorthogonal system.
- `PaperLib.NormedSpace.exists_equivNorm_infinite_equilateral`,
  `PaperLib.NormedSpace.exists_continuousLinearEquiv_isEquilateralFamily`: Mercourakis--Vassiliadis
  renorming theorem on arbitrary infinite-dimensional normed and Banach spaces.
- `PaperLib.Metric.not_exists_isEquilateralFamily_nat_of_finiteDimensional`: finite-dimensional
  obstruction.

## References

- S. K. Mercourakis and G. Vassiliadis, *Equilateral sets in infinite dimensional Banach spaces*,
  Proc. Amer. Math. Soc. 142 (2014), 205–212, DOI `10.1090/s0002-9939-2013-11746-6`.
- C. M. Petty, *Equilateral sets in Minkowski spaces*, Proc. Amer. Math. Soc. 29 (1971),
  369–374, DOI `10.1090/s0002-9939-1971-0275294-8`.
- F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Springer, 2016,
  DOI `10.1007/978-3-319-31557-7`.
-/

public section

open Filter Metric Set
open scoped NNReal Uniformity

namespace PaperLib.NormedSpace

section SupDualNorm

universe u v

variable {𝕜 : Type v} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Pointwise norm value $\max(\frac{1}{2}\|x\|, \sup_{n \in \mathbb{N}} \|f_n(x)\|)$ induced by
a sequence `f : ℕ → StrongDual 𝕜 E`. -/
noncomputable def supDualNormVal (f : ℕ → StrongDual 𝕜 E) (x : E) : ℝ :=
  max ((1 / 2 : ℝ) * ‖x‖) (⨆ n : ℕ, ‖f n x‖)

/-- Definitional unfolding of `PaperLib.NormedSpace.supDualNormVal`. -/
theorem supDualNormVal_def (f : ℕ → StrongDual 𝕜 E) (x : E) :
    supDualNormVal f x = max ((1 / 2 : ℝ) * ‖x‖) (⨆ n : ℕ, ‖f n x‖) := by rfl

/-- Boundedness of `n ↦ ‖f n x‖` when `f` has uniformly bounded operator norms. -/
theorem bddAbove_range_dual_norm_apply {f : ℕ → StrongDual 𝕜 E} {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C)
    (x : E) : BddAbove (Set.range fun n : ℕ ↦ ‖f n x‖) := by
  refine ⟨C * ‖x‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact ((f n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg x))

/-- Lower equivalence bound $\frac{1}{2}\|x\| \le \|x\|_{\mathrm{ren}}$. -/
theorem half_norm_le_supDualNormVal (f : ℕ → StrongDual 𝕜 E) (x : E) :
    (1 / 2 : ℝ) * ‖x‖ ≤ supDualNormVal f x :=
  le_max_left _ _

/-- Each functional value is controlled by `supDualNormVal`: `‖f n x‖ ≤ supDualNormVal f x`. -/
theorem norm_apply_le_supDualNormVal {f : ℕ → StrongDual 𝕜 E} (hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C)
    (n : ℕ) (x : E) : ‖f n x‖ ≤ supDualNormVal f x := by
  obtain ⟨C, hC⟩ := hbd
  exact (le_ciSup (bddAbove_range_dual_norm_apply hC x) n).trans (le_max_right _ _)

/-- Upper equivalence bound $\|x\|_{\mathrm{ren}} \le \max(\frac{1}{2}, C)\|x\|$. -/
theorem supDualNormVal_le {f : ℕ → StrongDual 𝕜 E} {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C) (x : E) :
    supDualNormVal f x ≤ max (1 / 2 : ℝ) C * ‖x‖ := by
  refine max_le ?_ (ciSup_le fun n ↦ ?_)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)
  · exact ((f n).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right ((hC n).trans (le_max_right _ _)) (norm_nonneg x))

/-- The renorm vanishes at zero. -/
@[simp]
theorem supDualNormVal_zero (f : ℕ → StrongDual 𝕜 E) : supDualNormVal f 0 = 0 := by
  simp [supDualNormVal]

/-- Negation preserves `supDualNormVal`. -/
@[simp]
theorem supDualNormVal_neg (f : ℕ → StrongDual 𝕜 E) (x : E) :
    supDualNormVal f (-x) = supDualNormVal f x := by
  simp [supDualNormVal]

/-- Scalar homogeneity of `supDualNormVal`. -/
theorem supDualNormVal_smul {f : ℕ → StrongDual 𝕜 E} (hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C)
    (c : 𝕜) (x : E) : supDualNormVal f (c • x) = ‖c‖ * supDualNormVal f x := by
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨C, hC⟩ := hbd
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsup : (⨆ n : ℕ, ‖f n (c • x)‖) = ‖c‖ * ⨆ n : ℕ, ‖f n x‖ := by
    refine le_antisymm (ciSup_le fun n ↦ ?_) ?_
    · rw [map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_range_dual_norm_apply hC x) n)
        hc_pos.le
    · rw [← le_div_iff₀' hc_pos]
      refine ciSup_le fun n ↦ ?_
      rw [le_div_iff₀' hc_pos, ← norm_smul, ← map_smul]
      exact le_ciSup (bddAbove_range_dual_norm_apply hC (c • x)) n
  rw [supDualNormVal_def, supDualNormVal_def, norm_smul, hsup, mul_max_of_nonneg _ _ hc_pos.le]
  congr 1
  ring

/-- Triangle inequality for `supDualNormVal`. -/
theorem supDualNormVal_add_le {f : ℕ → StrongDual 𝕜 E} (hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C)
    (x y : E) : supDualNormVal f (x + y) ≤ supDualNormVal f x + supDualNormVal f y := by
  refine max_le ?_ (ciSup_le fun n ↦ ?_)
  · calc (1 / 2 : ℝ) * ‖x + y‖
        ≤ (1 / 2 : ℝ) * (‖x‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_add_le x y) (by norm_num)
      _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 2 : ℝ) * ‖y‖ := by ring
      _ ≤ supDualNormVal f x + supDualNormVal f y :=
          add_le_add (half_norm_le_supDualNormVal f x) (half_norm_le_supDualNormVal f y)
  · calc ‖f n (x + y)‖
        = ‖f n x + f n y‖ := by rw [map_add]
      _ ≤ ‖f n x‖ + ‖f n y‖ := norm_add_le _ _
      _ ≤ supDualNormVal f x + supDualNormVal f y :=
          add_le_add (norm_apply_le_supDualNormVal hbd n x)
            (norm_apply_le_supDualNormVal hbd n y)

/-- The equivalent norm `supDualNormVal f` bundled as an `AddGroupNorm E`. -/
noncomputable def supDualAddGroupNorm (f : ℕ → StrongDual 𝕜 E)
    (hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) : AddGroupNorm E where
  toFun := supDualNormVal f
  map_zero' := supDualNormVal_zero f
  add_le' := supDualNormVal_add_le hbd
  neg' := supDualNormVal_neg f
  eq_zero_of_map_eq_zero' x hx := norm_eq_zero.mp <| by
    have hle := (half_norm_le_supDualNormVal f x).trans_eq hx
    linarith [norm_nonneg x]

/-- Evaluation of `PaperLib.NormedSpace.supDualAddGroupNorm`. -/
@[simp, grind =]
theorem supDualAddGroupNorm_apply (f : ℕ → StrongDual 𝕜 E)
    (hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) (x : E) :
    supDualAddGroupNorm f hbd x = supDualNormVal f x := by rfl

/-- The uniformity induced by `supDualAddGroupNorm f hbd` coincides with the uniformity of `E`. -/
theorem uniformity_supDualAddGroupNorm (f : ℕ → StrongDual 𝕜 E)
    (hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) :
    𝓤 E = @uniformity E (supDualAddGroupNorm f hbd).toNormedAddCommGroup.toUniformSpace := by
  obtain ⟨C, hC⟩ := id hbd
  let C' : ℝ≥0 := Real.toNNReal (max (1 / 2 : ℝ) C)
  have hC'_coe : (C' : ℝ) = max (1 / 2 : ℝ) C :=
    Real.coe_toNNReal _ (le_max_of_le_left (by norm_num))
  refine (supDualAddGroupNorm f hbd).uniformity_eq_of_le (C := C') (D := 2)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · change supDualNormVal f x ≤ (C' : ℝ) * ‖x‖
    rw [hC'_coe]
    exact supDualNormVal_le hC x
  · change ‖x‖ ≤ ((2 : ℝ≥0) : ℝ) * supDualNormVal f x
    have h := half_norm_le_supDualNormVal f x
    norm_num
    linarith

end SupDualNorm

section SupDualRenormSection

universe u v

/-- Type synonym equipping `E` with the equivalent norm `supDualNormVal f`, retaining the
uniformity and topology of `E` definitionally. -/
@[expose]
def SupDualRenorm (E : Type u) {𝕜 : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (_f : ℕ → StrongDual 𝕜 E) (_hbd : ∃ C : ℝ, ∀ n, ‖_f n‖ ≤ C) : Type u := E

namespace SupDualRenorm

variable {𝕜 : Type v} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : ℕ → StrongDual 𝕜 E} {hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C}

/-- Map from `E` into the renormed type `SupDualRenorm E f hbd`. -/
def ofOriginal (x : E) : SupDualRenorm E f hbd := x

/-- Map from `SupDualRenorm E f hbd` back to `E`. -/
def val (x : SupDualRenorm E f hbd) : E := x

@[simp]
theorem val_ofOriginal (x : E) : val (ofOriginal (f := f) (hbd := hbd) x) = x := by rfl

@[simp]
theorem ofOriginal_val (x : SupDualRenorm E f hbd) : ofOriginal (val x) = x := by rfl

/-- Compatible normed additive group instance on `SupDualRenorm E f hbd` preserving the uniformity
of `E`. -/
noncomputable instance : NormedAddCommGroup (SupDualRenorm E f hbd) :=
  (supDualAddGroupNorm f hbd).toNormedAddCommGroupOfUniformity
    (uniformity_supDualAddGroupNorm f hbd)

/-- Scalar module instance on `SupDualRenorm E f hbd` inherited from `E`. -/
instance : Module 𝕜 (SupDualRenorm E f hbd) :=
  inferInstanceAs (Module 𝕜 E)

/-- Compatible normed `𝕜`-space instance on `SupDualRenorm E f hbd`. -/
instance : NormedSpace 𝕜 (SupDualRenorm E f hbd) where
  norm_smul_le c x := by
    change supDualNormVal f (c • val x) ≤ ‖c‖ * supDualNormVal f (val x)
    exact (supDualNormVal_smul hbd c (val x)).le

/-- Completeness transfers from `E` to `SupDualRenorm E f hbd`. -/
instance [CompleteSpace E] : CompleteSpace (SupDualRenorm E f hbd) :=
  inferInstanceAs (CompleteSpace E)

/-- Evaluation of the norm on `SupDualRenorm E f hbd`. -/
@[simp, grind =]
theorem norm_eq (x : SupDualRenorm E f hbd) : ‖x‖ = supDualNormVal f (val x) := by rfl

/-- Evaluation of the distance on `SupDualRenorm E f hbd`. -/
@[simp, grind =]
theorem dist_eq (x y : SupDualRenorm E f hbd) :
    dist x y = supDualNormVal f (val x - val y) := by
  rw [dist_eq_norm]
  rfl

/-- Canonical `𝕜`-linear continuous equivalence from `SupDualRenorm E f hbd` back to `E`. -/
noncomputable def toOriginal : SupDualRenorm E f hbd ≃L[𝕜] E where
  toFun := val
  invFun := ofOriginal
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

@[simp]
theorem toOriginal_apply (x : SupDualRenorm E f hbd) : toOriginal x = val x := by rfl

@[simp]
theorem toOriginal_symm_apply (x : E) :
    (toOriginal (f := f) (hbd := hbd)).symm x = ofOriginal x := by rfl

/-- Lower norm comparability of `toOriginal`: $\frac{1}{2}\|x\|_E \le \|x\|_{\mathrm{ren}}$. -/
theorem half_norm_toOriginal_le (x : SupDualRenorm E f hbd) : ‖toOriginal x‖ ≤ 2 * ‖x‖ := by
  have h := half_norm_le_supDualNormVal f (val x)
  rw [toOriginal_apply, norm_eq]
  linarith

/-- Upper norm comparability of `toOriginal`: $\|x\|_{\mathrm{ren}} \le \max(\frac{1}{2}, C)\|x\|_E$
whenever `‖f n‖ ≤ C` for all `n`. -/
theorem norm_le_of_bound {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C) (x : SupDualRenorm E f hbd) :
    ‖x‖ ≤ max (1 / 2 : ℝ) C * ‖toOriginal x‖ :=
  supDualNormVal_le hC (val x)

/-- A bounded biorthogonal system `(e, f)` with `‖e n‖ = 1` becomes an infinite `1`-equilateral
sequence in `SupDualRenorm E f hbd`. -/
theorem isEquilateralFamily_of_biorthogonal {e : ℕ → E}
    (he_norm : ∀ n, ‖e n‖ = 1) (hbio : ∀ n m, f n (e m) = if n = m then 1 else 0) :
    PaperLib.Metric.IsEquilateralFamily 1
      (fun n ↦ (ofOriginal (f := f) (hbd := hbd) (e n))) := by
  refine PaperLib.Metric.isEquilateralFamily_iff.mpr ⟨one_pos, fun m n hmn ↦ ?_⟩
  dsimp only
  rw [dist_eq, val_ofOriginal, val_ofOriginal]
  refine le_antisymm (max_le ?_ (ciSup_le fun k ↦ ?_)) ?_
  · have htri : ‖e m - e n‖ ≤ 2 := by
      calc ‖e m - e n‖ ≤ ‖e m‖ + ‖e n‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [he_norm m, he_norm n]
        _ = 2 := by norm_num
    linarith
  · rw [map_sub, hbio k m, hbio k n]
    split_ifs <;> norm_num
  · have hm : f m (e m - e n) = 1 := by
      rw [map_sub, hbio m m, hbio m n]
      simp [hmn]
    have hle := norm_apply_le_supDualNormVal hbd m (e m - e n)
    simpa [hm] using hle

end SupDualRenorm

end SupDualRenormSection

section MercourakisVassiliadis

universe u v

variable {𝕜 : Type v} {E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Mercourakis--Vassiliadis Theorem (norm form)**: every infinite-dimensional normed space `E`
over `𝕜 ∈ {ℝ, ℂ}` admits an equivalent `𝕜`-norm `N : AddGroupNorm E` with
$\frac{1}{2}\|x\| \le N(x) \le 4\|x\|$ and a sequence `(a_n)_{n ∈ ℕ}` that is `1`-equilateral with
respect to `N`. -/
theorem exists_equivNorm_infinite_equilateral (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (N : AddGroupNorm E) (a : ℕ → E),
      (∀ (c : 𝕜) (x : E), N (c • x) = ‖c‖ * N x) ∧
      (∀ x : E, (1 / 2 : ℝ) * ‖x‖ ≤ N x ∧ N x ≤ 4 * ‖x‖) ∧
      (∀ n : ℕ, N (a n) = 1) ∧
      Pairwise fun m n ↦ N (a m - a n) = 1 := by
  obtain ⟨e, f, he_norm, hf_norm, hbio⟩ := exists_bounded_biorthogonal_nat (𝕜 := 𝕜) hinf
  have hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C := ⟨4, hf_norm⟩
  let N := supDualAddGroupNorm f hbd
  refine ⟨N, e, supDualNormVal_smul hbd, fun x ↦ ⟨half_norm_le_supDualNormVal f x, ?_⟩,
    fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · have hle := supDualNormVal_le hf_norm x
    rwa [max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 4)] at hle
  · refine le_antisymm (max_le ?_ (ciSup_le fun k ↦ ?_)) ?_
    · rw [he_norm n]; norm_num
    · rw [hbio k n]; split_ifs <;> norm_num
    · have hfn : f n (e n) = 1 := by simp [hbio n n]
      have hle := norm_apply_le_supDualNormVal hbd n (e n)
      simpa [N, hfn] using hle
  · have heq := (SupDualRenorm.isEquilateralFamily_of_biorthogonal (hbd := hbd)
      he_norm hbio).dist_eq hmn
    rw [SupDualRenorm.dist_eq, SupDualRenorm.val_ofOriginal, SupDualRenorm.val_ofOriginal] at heq
    simpa [N] using heq

/-- **Mercourakis--Vassiliadis Theorem (renormed-space form)**: every infinite-dimensional normed
space `E` over `𝕜 ∈ {ℝ, ℂ}` is bi-Lipschitz `𝕜`-linearly equivalent to a normed space `F` (which is
complete whenever `E` is complete) via an equivalence satisfying
$\frac{1}{2}\|x\| \le \|e(x)\| \le 4\|x\|$ and containing an infinite `1`-equilateral sequence. -/
theorem exists_continuousLinearEquiv_isEquilateralFamily (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ (F : Type u) (_ : NormedAddCommGroup F) (_ : NormedSpace 𝕜 F)
      (_ : CompleteSpace E → CompleteSpace F)
      (e : E ≃L[𝕜] F) (a : ℕ → F),
      (∀ x : E, (1 / 2 : ℝ) * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ 4 * ‖x‖) ∧
      PaperLib.Metric.IsEquilateralFamily 1 a := by
  obtain ⟨u, f, hu_norm, hf_norm, hbio⟩ := exists_bounded_biorthogonal_nat (𝕜 := 𝕜) hinf
  have hbd : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C := ⟨4, hf_norm⟩
  let F := SupDualRenorm E f hbd
  refine ⟨F, inferInstance, inferInstance, fun _ ↦ inferInstance,
    SupDualRenorm.toOriginal.symm,
    fun n ↦ (SupDualRenorm.ofOriginal (f := f) (hbd := hbd) (u n)),
    fun x ↦ ⟨?_, ?_⟩, SupDualRenorm.isEquilateralFamily_of_biorthogonal hu_norm hbio⟩
  · exact half_norm_le_supDualNormVal f x
  · have hle := SupDualRenorm.norm_le_of_bound (hbd := hbd) hf_norm (SupDualRenorm.ofOriginal x)
    rw [max_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 4)] at hle
    exact hle

end MercourakisVassiliadis

end PaperLib.NormedSpace

namespace PaperLib.Metric

section FiniteDimObstruction

/-- **Finite-dimensional obstruction**: no finite-dimensional normed space over `𝕜 ∈ {ℝ, ℂ}`
admits a bounded infinite `r`-equilateral sequence, and any `1`-equilateral sequence in a
finite-dimensional normed space would lie in a closed ball of radius `‖a 0‖ + 1`, so no infinite
equilateral family `ℕ → E` exists. -/
theorem not_exists_isEquilateralFamily_nat_of_finiteDimensional {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    ¬ ∃ (r : ℝ) (a : ℕ → E), IsEquilateralFamily r a := by
  rintro ⟨r, a, ha⟩
  have hr : 0 < r := ha.pos
  have : ProperSpace E := FiniteDimensional.proper_rclike 𝕜 E
  have hmem : ∀ n : ℕ, a n ∈ closedBall (a 0) r := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact mem_closedBall_self hr.le
    · rw [mem_closedBall, dist_comm, ha.dist_eq hn0.symm]
  obtain ⟨x, _, φ, hφ_mono, hφ_tend⟩ :=
    (isCompact_closedBall (a 0) r).tendsto_subseq hmem
  have hcauchy : CauchySeq (a ∘ φ) := hφ_tend.cauchySeq
  rw [_root_.Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy r hr
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := hφ_mono.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N))
  rw [Function.comp_apply, Function.comp_apply, ha.dist_eq hne] at hlt
  exact lt_irrefl r hlt

end FiniteDimObstruction

end PaperLib.Metric
