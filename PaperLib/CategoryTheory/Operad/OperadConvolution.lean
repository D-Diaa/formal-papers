module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.CategoryTheory.Operad.DGOperad

import Mathlib.Tactic.Abel

/-!
# Operadic Convolution Pre-Lie and Differential Graded Lie Algebra

The graded convolution complex `OperadConv C P = ⨁ p : ℤ, OperadConvPiece C P p` from a
coaugmented differential graded linear cooperad `C` to a differential graded linear operad `P`,
carrying the convolution differential `∂`, the infinitesimal pre-Lie convolution product `⋆`
satisfying the graded Leibniz rule and graded pre-Lie identity, and the resulting degree-`0`
differential graded Lie algebra structure (`OperadConv.isDGLieAlgebra`).
-/

public section

open scoped DirectSum TensorProduct

namespace CategoryTheory.Operad

universe uR uP uC

section Convolution

variable {R : Type uR} [CommRing R]

private theorem tensorMap_sum_left {M M' N N' ι : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (s : Finset ι) (f : ι → M →ₗ[R] M') (g : N →ₗ[R] N') (w : M ⊗[R] N) :
    TensorProduct.map (∑ i ∈ s, f i) g w = ∑ i ∈ s, TensorProduct.map (f i) g w := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => simp only [TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.sum_tmul]
  | add _ _ hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

private theorem tensorMap_sum_right {M M' N N' ι : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (s : Finset ι) (f : M →ₗ[R] M') (g : ι → N →ₗ[R] N') (w : M ⊗[R] N) :
    TensorProduct.map f (∑ i ∈ s, g i) w = ∑ i ∈ s, TensorProduct.map f (g i) w := by
  induction w using TensorProduct.inductionOn with
  | tmul _ _ => simp only [TensorProduct.map_tmul, LinearMap.sum_apply, TensorProduct.tmul_sum]
  | add _ _ hx hy => simp only [map_add, hx, hy, Finset.sum_add_distrib]

/-- If `a - b = k + k`, then `(-1)^a = (-1)^b` cast to `R`. -/
theorem negOnePow_cast_eq {a b : ℤ} (k : ℤ) (h : a - b = k + k) :
    ((a.negOnePow : ℤ) : R) = ((b.negOnePow : ℤ) : R) := by
  refine congrArg (fun u : ℤˣ ↦ ((u : ℤ) : R)) ?_
  rw [Int.negOnePow_eq_iff]; exact ⟨k, h⟩

variable (C : DGLinearCooperad.{uR, uC} R) (P : DGLinearOperad.{uR, uP} R)

/-- Raw convolution differential of degree `p`: `∂(α)_k = d_P ∘ α_k - (-1)^p α_k ∘ d_C`. -/
def rawConvDiff (p : ℤ) (α : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) : C.Coop k →ₗ[R] P.Op k :=
  P.diff k ∘ₗ α k - ((p.negOnePow : ℤ) : R) • (α k ∘ₗ C.diff k)

theorem rawConvDiff_def (p : ℤ) (α : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvDiff C P p α k = P.diff k ∘ₗ α k - ((p.negOnePow : ℤ) : R) • (α k ∘ₗ C.diff k) := by
  rfl

@[simp] theorem rawConvDiff_apply (p : ℤ) (α : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ)
    (x : C.Coop k) :
    rawConvDiff C P p α k x = P.diff k (α k x) - ((p.negOnePow : ℤ) : R) • α k (C.diff k x) := by
  rfl

theorem rawConvDiff_homogeneous {p : ℤ} {α : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hα : ∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece p)
    (k : ℕ) : TauCeti.LinearMap.IsHomogeneous (rawConvDiff C P p α k)
      (C.grading k).piece (P.grading k).piece (p + 1) := by
  have h2 := (hα k).comp (C.isHomogeneous_diff k); rw [add_comm 1 p] at h2
  exact ((P.isHomogeneous_diff k).comp (hα k)).sub (h2.smul _)

theorem rawConvDiff_sq (p : ℤ) (α : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvDiff C P (p + 1) (rawConvDiff C P p α) k = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [rawConvDiff_apply, map_sub, map_smul, P.diff_sq, C.diff_sq, map_zero, smul_zero,
    Int.negOnePow_succ, Units.val_neg, Int.cast_neg, neg_smul, sub_zero, zero_sub, sub_neg_eq_add,
    LinearMap.zero_apply, neg_add_cancel]

/-- A single `(m, n, i)`-summand of the infinitesimal operadic convolution product. -/
noncomputable def rawConvProdTerm (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) {k : ℕ}
    (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)) : C.Coop k →ₗ[R] P.Op k :=
  (castFamily R P.Op h).toLinearMap ∘ₗ P.pComp m n i ∘ₗ
    TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q) (β n) ∘ₗ
    C.pDecomp m n i ∘ₗ (castFamily R C.Coop h.symm).toLinearMap

theorem rawConvProdTerm_def (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) {k : ℕ}
    (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)) :
    rawConvProdTerm C P q α β m n h i =
      (castFamily R P.Op h).toLinearMap ∘ₗ P.pComp m n i ∘ₗ
        TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q) (β n) ∘ₗ
        C.pDecomp m n i ∘ₗ (castFamily R C.Coop h.symm).toLinearMap := by rfl

theorem rawConvProdTerm_apply (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) {k : ℕ}
    (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)) (x : C.Coop k) :
    rawConvProdTerm C P q α β m n h i x =
      castFamily R P.Op h (P.pComp m n i
        (TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q) (β n)
          (C.pDecomp m n i (castFamily R C.Coop h.symm x)))) := by rfl

theorem rawConvProdTerm_zero_left (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) {k : ℕ}
    (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)) (hα : α (m + 1) = 0) :
    rawConvProdTerm C P q α β m n h i = 0 := by
  ext x; simp [rawConvProdTerm_apply, hα]

theorem rawConvProdTerm_zero_right (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) {k : ℕ}
    (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)) (hβ : β n = 0) :
    rawConvProdTerm C P q α β m n h i = 0 := by
  ext x; simp [rawConvProdTerm_apply, hβ]

/-- Infinitesimal operadic convolution product `α ⋆ β` for `β` of degree `q`. -/
noncomputable def rawConvProd (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    C.Coop k →ₗ[R] P.Op k :=
  ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
    if h : m ≤ k ∧ i ≤ m then rawConvProdTerm C P q α β m (k - m) (by omega) ⟨i, by omega⟩
    else 0

theorem rawConvProd_def (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvProd C P q α β k =
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
        if h : m ≤ k ∧ i ≤ m then rawConvProdTerm C P q α β m (k - m) (by omega) ⟨i, by omega⟩
        else 0 := by rfl

theorem rawConvProd_apply (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) (x : C.Coop k) :
    rawConvProd C P q α β k x =
      ∑ m ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
        (if h : m ≤ k ∧ i ≤ m then rawConvProdTerm C P q α β m (k - m) (by omega) ⟨i, by omega⟩
        else 0) x := by
  simp only [rawConvProd_def, LinearMap.sum_apply]

private theorem rawConvProd_add_left (q : ℤ) (α₁ α₂ β : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvProd C P q (α₁ + α₂) β k = rawConvProd C P q α₁ β k + rawConvProd C P q α₂ β k := by
  ext x; simp only [rawConvProd, LinearMap.add_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp [rawConvProdTerm, LinearMap.add_comp, TensorProduct.map_add_left]

private theorem rawConvProd_smul_left (q : ℤ) (r : R) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvProd C P q (r • α) β k = r • rawConvProd C P q α β k := by
  ext x; simp only [rawConvProd, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp [rawConvProdTerm, LinearMap.smul_comp, TensorProduct.map_smul_left]

private theorem rawConvProd_add_right (q : ℤ) (α β₁ β₂ : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvProd C P q α (β₁ + β₂) k = rawConvProd C P q α β₁ k + rawConvProd C P q α β₂ k := by
  ext x; simp only [rawConvProd, LinearMap.add_apply, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp [rawConvProdTerm, TensorProduct.map_add_right]

private theorem rawConvProd_smul_right (q : ℤ) (r : R) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvProd C P q α (r • β) k = r • rawConvProd C P q α β k := by
  ext x; simp only [rawConvProd, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  split_ifs <;> simp [rawConvProdTerm, TensorProduct.map_smul_right]

theorem rawConvProdTerm_homogeneous {p q : ℤ} {α β : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hα : ∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece p)
    (hβ : ∀ n, TauCeti.LinearMap.IsHomogeneous (β n) (C.grading n).piece (P.grading n).piece q)
    {k : ℕ} (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)) :
    TauCeti.LinearMap.IsHomogeneous (rawConvProdTerm C P q α β m n h i)
      (C.grading k).piece (P.grading k).piece (p + q) := by
  have htw : TauCeti.LinearMap.IsHomogeneous ((C.grading (m + 1)).koszulTwist q)
      (C.grading (m + 1)).piece (C.grading (m + 1)).piece 0 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      simpa only [add_zero] using (C.grading (m + 1)).koszulTwist_mem_piece hx q
  have hαt : TauCeti.LinearMap.IsHomogeneous (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q)
      (C.grading (m + 1)).piece (P.grading (m + 1)).piece p := by
    simpa only [zero_add] using (hα (m + 1)).comp htw
  simpa only [rawConvProdTerm, zero_add, add_zero] using
    (castFamily_isHomogeneous R P.grading h).comp ((P.pComp_homogeneous m n i).comp
      ((hαt.tensorProduct (hβ n)).comp
        ((C.pDecomp_homogeneous m n i).comp (castFamily_isHomogeneous R C.grading h.symm))))

theorem rawConvProd_homogeneous {p q : ℤ} {α β : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hα : ∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece p)
    (hβ : ∀ n, TauCeti.LinearMap.IsHomogeneous (β n) (C.grading n).piece (P.grading n).piece q)
    (k : ℕ) : TauCeti.LinearMap.IsHomogeneous (rawConvProd C P q α β k)
      (C.grading k).piece (P.grading k).piece (p + q) :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
    simp only [rawConvProd, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ ↦ Submodule.sum_mem _ fun i _ ↦ ?_
    split_ifs with h
    · exact (rawConvProdTerm_homogeneous C P hα hβ m (k - m) (by omega) ⟨i, by omega⟩).map_mem hx
    · simp

private theorem rawConvProdTerm_leibniz {p q : ℤ} {α β : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hα : ∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece p)
    {k : ℕ} (m n : ℕ) (h : m + n = k) (i : Fin (m + 1)) :
    P.diff k ∘ₗ rawConvProdTerm C P q α β m n h i -
      (((p + q).negOnePow : ℤ) : R) • (rawConvProdTerm C P q α β m n h i ∘ₗ C.diff k) =
    rawConvProdTerm C P q (rawConvDiff C P p α) β m n h i +
      ((p.negOnePow : ℤ) : R) • rawConvProdTerm C P (q + 1) α (rawConvDiff C P q β) m n h i := by
  subst h
  have hmid :
      ((P.diff (m + 1)).rTensor (P.Op n) +
        TensorProduct.map ((P.grading (m + 1)).koszulTwist 1) (P.diff n)) ∘ₗ
        TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q) (β n) -
      (((p + q).negOnePow : ℤ) : R) •
        (TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q) (β n) ∘ₗ
          ((C.diff (m + 1)).rTensor (C.Coop n) +
            TensorProduct.map ((C.grading (m + 1)).koszulTwist 1) (C.diff n))) =
      TensorProduct.map (rawConvDiff C P p α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q) (β n) +
      ((p.negOnePow : ℤ) : R) •
        TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist (q + 1))
          (rawConvDiff C P q β n) := by
    refine TensorProduct.ext ((C.grading (m + 1)).linearMap_ext fun dx x hx ↦
      LinearMap.ext fun y ↦ ?_)
    simp only [LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      TensorProduct.map_tmul, rawConvDiff, map_add, map_smul, TensorProduct.sub_tmul,
      TensorProduct.tmul_sub, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      (C.grading (m + 1)).koszulTwist_apply_of_mem hx,
      (C.grading (m + 1)).koszulTwist_apply_of_mem (C.diff_mem hx),
      (P.grading (m + 1)).koszulTwist_apply_of_mem ((hα (m + 1)).map_mem hx),
      smul_add, smul_sub, smul_smul, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
    rw [negOnePow_cast_eq (R := R) q (a := p + q + q * (dx + 1)) (b := q * dx + p) (by ring),
      negOnePow_cast_eq (R := R) 0 (a := p + q + (1 * dx + q * dx))
        (b := p + (q + (q + 1) * dx)) (by ring),
      negOnePow_cast_eq (R := R) 0 (a := q * dx + 1 * (dx + p))
        (b := p + (q + 1) * dx) (by ring)]; abel
  refine LinearMap.ext fun c ↦ ?_
  have hP := LinearMap.congr_fun (P.pComp_leibniz m n i)
    (TensorProduct.map (α (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist q) (β n) (C.pDecomp m n i c))
  have hC := LinearMap.congr_fun (C.pDecomp_leibniz m n i) c
  have hm := LinearMap.congr_fun hmid (C.pDecomp m n i c)
  simp only [rawConvProdTerm, castFamily_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
    LinearMap.comp_id, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.comp_apply] at hP hC hm ⊢
  rw [hP, hC, ← map_smul, ← map_sub, hm, map_add, map_smul]

theorem rawConvProd_leibniz {p q : ℤ} {α β : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hα : ∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece p)
    (k : ℕ) :
    rawConvDiff C P (p + q) (rawConvProd C P q α β) k =
      rawConvProd C P q (rawConvDiff C P p α) β k +
      ((p.negOnePow : ℤ) : R) • rawConvProd C P (q + 1) α (rawConvDiff C P q β) k := by
  refine LinearMap.ext fun c ↦ ?_
  simp only [rawConvDiff, rawConvProd, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sum, Finset.smul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · exact LinearMap.congr_fun (rawConvProdTerm_leibniz C P hα m (k - m) (by omega) ⟨i, by omega⟩) c
  · simp

private theorem gradedSwap23_map_triple {q r : ℤ} {a b c : ℕ}
    {α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hβ : ∀ n, TauCeti.LinearMap.IsHomogeneous (β n) (C.grading n).piece (P.grading n).piece q)
    (hγ : ∀ n, TauCeti.LinearMap.IsHomogeneous (γ n) (C.grading n).piece (P.grading n).piece r) :
    gradedSwap23 (P.grading (a + 2)) (P.grading b) (P.grading c) ∘ₗ
      TensorProduct.map
        (TensorProduct.map (α (a + 2) ∘ₗ (C.grading (a + 2)).koszulTwist (q + r))
          (β b ∘ₗ (C.grading b).koszulTwist r)) (γ c) =
    (((q * r).negOnePow : ℤ) : R) •
      (TensorProduct.map
        (TensorProduct.map (α (a + 2) ∘ₗ (C.grading (a + 2)).koszulTwist (r + q))
          (γ c ∘ₗ (C.grading c).koszulTwist q)) (β b) ∘ₗ
      gradedSwap23 (C.grading (a + 2)) (C.grading b) (C.grading c)) := by
  refine TensorProduct.ext (TensorProduct.ext ((C.grading (a + 2)).linearMap_ext fun dx x hx ↦
    (C.grading b).linearMap_ext fun dy y hy ↦ (C.grading c).linearMap_ext fun dz z hz ↦ ?_))
  simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    TensorProduct.mk_apply, TensorProduct.map_tmul,
    (C.grading (a + 2)).koszulTwist_apply_of_mem hx, (C.grading b).koszulTwist_apply_of_mem hy,
    (C.grading c).koszulTwist_apply_of_mem hz, map_smul, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, gradedSwap23_tmul_of_mem (P.grading (a + 2)) (P.grading b)
      (P.grading c) _ ((hβ b).map_mem hy) ((hγ c).map_mem hz),
    gradedSwap23_tmul_of_mem (C.grading (a + 2)) (C.grading b) (C.grading c) _ hy hz,
    smul_smul, add_comm r q, ← Int.cast_mul, ← Units.val_mul, ← Int.negOnePow_add]
  congr 3; exact negOnePow_cast_eq (R := R) (r * dy) (by ring)

private theorem rawConvProdTerm_seq {q r : ℤ} {α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n}
    {k m b₁ c₁ c₂ n₂ : ℕ} (a b c : ℕ)
    (hm : a + b = m) (hb₁ : b + 1 = b₁) (hc₁ : c = c₁) (hc₂ : c = c₂) (hn₂ : b + c = n₂)
    (h₁ : m + c₁ = k) (h₂ : a + n₂ = k) (i : Fin (a + 1)) (j : Fin (b + 1))
    {iL : ℕ} (hiL : iL = i.1 + j.1) {hiLb : iL < m + 1} :
    (castFamily R P.Op h₁).toLinearMap ∘ₗ P.pComp m c₁ ⟨iL, hiLb⟩ ∘ₗ
      TensorProduct.map
        (rawConvProdTerm C P q α β a b₁ (by omega) i ∘ₗ (C.grading (m + 1)).koszulTwist r)
        (γ c₁) ∘ₗ C.pDecomp m c₁ ⟨iL, hiLb⟩ ∘ₗ (castFamily R C.Coop h₁.symm).toLinearMap =
    (castFamily R P.Op h₂).toLinearMap ∘ₗ P.pComp a n₂ i ∘ₗ
      TensorProduct.map (α (a + 1) ∘ₗ (C.grading (a + 1)).koszulTwist (q + r))
        (rawConvProdTerm C P r β γ b c₂ (by omega) j) ∘ₗ
      C.pDecomp a n₂ i ∘ₗ (castFamily R C.Coop h₂.symm).toLinearMap := by
  subst hm hb₁ hc₁ hc₂ hn₂ h₂ hiL
  rw [show h₁ = Nat.add_assoc a b c from Subsingleton.elim _ _]
  let M := TensorProduct.map
    (TensorProduct.map (α (a + 1) ∘ₗ (C.grading (a + 1)).koszulTwist (q + r))
      (β (b + 1) ∘ₗ (C.grading (b + 1)).koszulTwist r)) (γ c)
  have hLmid : TensorProduct.map (rawConvProdTerm C P q α β a (b + 1) rfl i ∘ₗ
        (C.grading (a + b + 1)).koszulTwist r) (γ c) =
      (P.pComp a (b + 1) i).rTensor (P.Op c) ∘ₗ M ∘ₗ
        (C.pDecomp a (b + 1) i).rTensor (C.Coop c) := by
    refine TensorProduct.ext (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_)
    have htw := LinearMap.congr_fun (C.pDecomp_koszulTwist a (b + 1) i r) u
    simp only [M, rawConvProdTerm, castFamily_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
      LinearMap.comp_id, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
      TensorProduct.map_tmul, LinearMap.rTensor_tmul] at htw ⊢
    change (P.pComp a (b + 1) i) ((TensorProduct.map _ _) ((C.pDecomp a (b + 1) i)
      (((C.grading (a + (b + 1))).koszulTwist r) u))) ⊗ₜ[R] (γ c) v = _
    rw [← htw]
    induction C.pDecomp a (b + 1) i u using TensorProduct.inductionOn with
    | tmul _ _ =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply ((C.grading (a + 1)).koszulTwist q),
        TauCeti.InternalGrading.koszulTwist_comp]
    | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
  have hRmid : TensorProduct.map (α (a + 1) ∘ₗ (C.grading (a + 1)).koszulTwist (q + r))
        (rawConvProdTerm C P r β γ b c rfl j) =
      (P.pComp b c j).lTensor (P.Op (a + 1)) ∘ₗ
        TensorProduct.map (α (a + 1) ∘ₗ (C.grading (a + 1)).koszulTwist (q + r))
          (TensorProduct.map (β (b + 1) ∘ₗ (C.grading (b + 1)).koszulTwist r) (γ c)) ∘ₗ
        (C.pDecomp b c j).lTensor (C.Coop (a + 1)) :=
    TensorProduct.ext (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
      simp only [rawConvProdTerm, castFamily_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp,
        LinearMap.comp_id, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
        TensorProduct.map_tmul, LinearMap.lTensor_tmul])
  have hassoc :
      (TensorProduct.assoc R (P.Op (a + 1)) (P.Op (b + 1)) (P.Op c)).toLinearMap ∘ₗ M ∘ₗ
        (TensorProduct.assoc R (C.Coop (a + 1)) (C.Coop (b + 1)) (C.Coop c)).symm.toLinearMap =
      TensorProduct.map (α (a + 1) ∘ₗ (C.grading (a + 1)).koszulTwist (q + r))
        (TensorProduct.map (β (b + 1) ∘ₗ (C.grading (b + 1)).koszulTwist r) (γ c)) :=
    TensorProduct.ext (LinearMap.ext fun _ ↦ TensorProduct.ext (LinearMap.ext fun _ ↦
      LinearMap.ext fun _ ↦ by simp [M]))
  simp only [castFamily_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id]
  rw [hLmid, hRmid]; refine LinearMap.ext fun x ↦ ?_
  have hP := LinearMap.congr_fun (P.pComp_seq_assoc a b c i j)
  have hC := LinearMap.congr_fun (C.pDecomp_seq_coassoc a b c i j) x
  have ha := LinearMap.congr_fun hassoc
  simp only [LinearMap.comp_apply] at hP hC ha ⊢; rw [hP, hC, ha]

private theorem rawConvProdTerm_par_mid {q r : ℤ} (α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n)
    (a b c : ℕ) (j : Fin (a + 2)) :
    TensorProduct.map
      (rawConvProdTerm C P q α β (a + 1) b (by omega) j ∘ₗ (C.grading (a + b + 1)).koszulTwist r)
      (γ c) =
    ((castFamily R P.Op (by omega : a + 1 + b = a + b + 1)).toLinearMap ∘ₗ
        P.pComp (a + 1) b j).rTensor (P.Op c) ∘ₗ
      TensorProduct.map
        (TensorProduct.map (α (a + 2) ∘ₗ (C.grading (a + 2)).koszulTwist (q + r))
          (β b ∘ₗ (C.grading b).koszulTwist r)) (γ c) ∘ₗ
      (C.pDecomp (a + 1) b j ∘ₗ
        (castFamily R C.Coop (by omega : a + b + 1 = a + 1 + b)).toLinearMap).rTensor
        (C.Coop c) := by
  refine TensorProduct.ext (LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_)
  have hcast := LinearMap.congr_fun
    (castFamily_koszulTwist R C.grading (by omega : a + b + 1 = a + 1 + b) r) u
  have htw := LinearMap.congr_fun (C.pDecomp_koszulTwist (a + 1) b j r)
    (castFamily R C.Coop (by omega : a + b + 1 = a + 1 + b) u)
  simp only [rawConvProdTerm, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
    LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap] at hcast htw ⊢
  rw [hcast, ← htw]
  induction C.pDecomp (a + 1) b j (castFamily R C.Coop (by omega : a + b + 1 = a + 1 + b) u)
      using TensorProduct.inductionOn with
  | tmul _ _ =>
    simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
    rw [← LinearMap.comp_apply ((C.grading (a + 2)).koszulTwist q),
      TauCeti.InternalGrading.koszulTwist_comp]
  | add _ _ hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]

private theorem rawConvProdTerm_par {q r : ℤ} {α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hβ : ∀ n, TauCeti.LinearMap.IsHomogeneous (β n) (C.grading n).piece (P.grading n).piece q)
    (hγ : ∀ n, TauCeti.LinearMap.IsHomogeneous (γ n) (C.grading n).piece (P.grading n).piece r)
    {k m₁ m₂ a₁ b₁ b₂ c₁ c₂ : ℕ} (a b c : ℕ)
    (ha₁ : a + 1 = a₁) (hm₁ : a + b = m₁) (hm₂ : a + c = m₂)
    (hb₁ : b = b₁) (hb₂ : b = b₂) (hc₁ : c = c₁) (hc₂ : c = c₂)
    (h₁ : m₁ + c₁ = k) (h₂ : m₂ + b₂ = k) (i j : Fin (a + 2)) (hij : i.1 < j.1)
    {hiLb : i.1 < m₁ + 1} {hjLb : j.1 < a₁ + 1} {hiRb : j.1 - 1 + c < m₂ + 1}
    {hjRb : i.1 < a₁ + 1} :
    (castFamily R P.Op h₁).toLinearMap ∘ₗ P.pComp m₁ c₁ ⟨i.1, hiLb⟩ ∘ₗ
      TensorProduct.map
        (rawConvProdTerm C P q α β a₁ b₁ (by omega) ⟨j.1, hjLb⟩ ∘ₗ
          (C.grading (m₁ + 1)).koszulTwist r) (γ c₁) ∘ₗ
      C.pDecomp m₁ c₁ ⟨i.1, hiLb⟩ ∘ₗ (castFamily R C.Coop h₁.symm).toLinearMap =
    (((q * r).negOnePow : ℤ) : R) •
      ((castFamily R P.Op h₂).toLinearMap ∘ₗ P.pComp m₂ b₂ ⟨j.1 - 1 + c, hiRb⟩ ∘ₗ
        TensorProduct.map
          (rawConvProdTerm C P r α γ a₁ c₂ (by omega) ⟨i.1, hjRb⟩ ∘ₗ
            (C.grading (m₂ + 1)).koszulTwist q) (β b₂) ∘ₗ
        C.pDecomp m₂ b₂ ⟨j.1 - 1 + c, hiRb⟩ ∘ₗ (castFamily R C.Coop h₂.symm).toLinearMap) := by
  subst ha₁ hm₁ hm₂ hb₁ hb₂ hc₁ hc₂ h₂
  rw [show (⟨j.1, hjLb⟩ : Fin (a + 1 + 1)) = j from Fin.ext rfl,
    show (⟨i.1, hjRb⟩ : Fin (a + 1 + 1)) = i from Fin.ext rfl,
    show h₁ = Nat.add_right_comm a b c from Subsingleton.elim _ _,
    rawConvProdTerm_par_mid C P α β γ a b c j, rawConvProdTerm_par_mid C P α γ β a c b i]
  simp only [castFamily_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_id]
  have hC' :
      (C.pDecomp (a + 1) b j ∘ₗ
          (castFamily R C.Coop (by omega : a + b + 1 = a + 1 + b)).toLinearMap).rTensor (C.Coop c)
          ∘ₗ C.pDecomp (a + b) c ⟨i.1, by omega⟩ ∘ₗ
          (castFamily R C.Coop (Nat.add_right_comm a b c).symm).toLinearMap =
      gradedSwap23 (C.grading (a + 2)) (C.grading c) (C.grading b) ∘ₗ
        (C.pDecomp (a + 1) c i ∘ₗ
          (castFamily R C.Coop (by omega : a + c + 1 = a + 1 + c)).toLinearMap).rTensor (C.Coop b)
          ∘ₗ C.pDecomp (a + c) b ⟨j.1 - 1 + c, by omega⟩ := by
    refine LinearMap.ext fun x ↦ ?_
    have h1 := LinearMap.congr_fun (C.pDecomp_par_coassoc a b c i j hij)
      (castFamily R C.Coop (Nat.add_right_comm a b c).symm x)
    have hinv := LinearMap.congr_fun
      (gradedSwap23_involutive (C.grading (a + 2)) (C.grading b) (C.grading c))
      (((C.pDecomp (a + 1) b j ∘ₗ
          (castFamily R C.Coop (by omega : a + b + 1 = a + 1 + b)).toLinearMap).rTensor (C.Coop c))
        (C.pDecomp (a + b) c ⟨i.1, by omega⟩
          (castFamily R C.Coop (Nat.add_right_comm a b c).symm x)))
    have hcc : castFamily R C.Coop (Nat.add_right_comm a b c)
        (castFamily R C.Coop (Nat.add_right_comm a b c).symm x) = x := by
      have := LinearMap.congr_fun
        (castFamily_comp_castFamily R C.Coop (Nat.add_right_comm a b c).symm
          (Nat.add_right_comm a b c)) x
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, castFamily_rfl,
        LinearEquiv.refl_apply] using this
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply] at h1 hinv ⊢
    rw [← hinv, ← h1, hcc]
  have hswap' :
      gradedSwap23 (P.grading (a + 2)) (P.grading b) (P.grading c) ∘ₗ
        TensorProduct.map
          (TensorProduct.map (α (a + 2) ∘ₗ (C.grading (a + 2)).koszulTwist (q + r))
            (β b ∘ₗ (C.grading b).koszulTwist r)) (γ c) ∘ₗ
        gradedSwap23 (C.grading (a + 2)) (C.grading c) (C.grading b) =
      (((q * r).negOnePow : ℤ) : R) •
        TensorProduct.map
          (TensorProduct.map (α (a + 2) ∘ₗ (C.grading (a + 2)).koszulTwist (r + q))
            (γ c ∘ₗ (C.grading c).koszulTwist q)) (β b) := by
    rw [← LinearMap.comp_assoc (gradedSwap23 _ _ _),
      gradedSwap23_map_triple C P (a := a) (b := b) (c := c) (α := α) hβ hγ,
      LinearMap.smul_comp, LinearMap.comp_assoc, gradedSwap23_involutive, LinearMap.comp_id]
  refine LinearMap.ext fun x ↦ ?_
  have hP := LinearMap.congr_fun (P.pComp_par_assoc a b c i j hij)
  have hC := LinearMap.congr_fun hC' x; have hs := LinearMap.congr_fun hswap'
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hP hC hs ⊢
  rw [hP, hC, hs, map_smul, map_smul]

private noncomputable def preLieTermL (q r : ℤ) (α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ)
    (t : ℕ × ℕ × ℕ × ℕ) : C.Coop k →ₗ[R] P.Op k :=
  if h : t.1 ≤ k ∧ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1 then
    (castFamily R P.Op (by omega : t.1 + (k - t.1) = k)).toLinearMap ∘ₗ
      P.pComp t.1 (k - t.1) ⟨t.2.1, by omega⟩ ∘ₗ
      TensorProduct.map
        (rawConvProdTerm C P q α β t.2.2.1 (t.1 + 1 - t.2.2.1) (by omega) ⟨t.2.2.2, by omega⟩ ∘ₗ
          (C.grading (t.1 + 1)).koszulTwist r) (γ (k - t.1)) ∘ₗ
      C.pDecomp t.1 (k - t.1) ⟨t.2.1, by omega⟩ ∘ₗ
      (castFamily R C.Coop (by omega : k = t.1 + (k - t.1))).toLinearMap
  else 0

private noncomputable def preLieTermR (q r : ℤ) (α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ)
    (t : ℕ × ℕ × ℕ × ℕ) : C.Coop k →ₗ[R] P.Op k :=
  if h : t.1 ≤ k ∧ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ k - t.1 ∧ t.2.2.2 ≤ t.2.2.1 then
    (castFamily R P.Op (by omega : t.1 + (k - t.1) = k)).toLinearMap ∘ₗ
      P.pComp t.1 (k - t.1) ⟨t.2.1, by omega⟩ ∘ₗ
      TensorProduct.map (α (t.1 + 1) ∘ₗ (C.grading (t.1 + 1)).koszulTwist (q + r))
        (rawConvProdTerm C P r β γ t.2.2.1 (k - t.1 - t.2.2.1) (by omega) ⟨t.2.2.2, by omega⟩) ∘ₗ
      C.pDecomp t.1 (k - t.1) ⟨t.2.1, by omega⟩ ∘ₗ
      (castFamily R C.Coop (by omega : k = t.1 + (k - t.1))).toLinearMap
  else 0

private def preLieBox (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (k + 1) ×ˢ Finset.range (k + 1) ×ˢ Finset.range (k + 2) ×ˢ Finset.range (k + 2)

private theorem rawConvProd_range_extend (q : ℤ) (α β : ∀ n, C.Coop n →ₗ[R] P.Op n)
    {n N : ℕ} (hN : n + 1 ≤ N) :
    rawConvProd C P q α β n = ∑ a ∈ Finset.range N, ∑ j ∈ Finset.range N,
      if h : a ≤ n ∧ j ≤ a then rawConvProdTerm C P q α β a (n - a) (by omega) ⟨j, by omega⟩
      else 0 := by
  rw [rawConvProd, Finset.sum_subset (Finset.range_mono hN)]
  · refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_subset (Finset.range_mono hN) fun j _ hnj ↦ ?_
    simp only [Finset.mem_range] at ha hnj; exact dite_eq_right (by omega)
  · intro a _ hna; refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [Finset.mem_range] at hna; exact dite_eq_right (by omega)

private theorem preLie_expandL (q r : ℤ) (α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvProd C P r (rawConvProd C P q α β) γ k =
      ∑ t ∈ (preLieBox k).filter (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1),
        preLieTermL C P q r α β γ k t := by
  rw [show ∑ t ∈ (preLieBox k).filter
        (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1),
        preLieTermL C P q r α β γ k t = ∑ t ∈ preLieBox k, preLieTermL C P q r α β γ k t from
    Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt ↦ by
      simp only [Finset.mem_filter, ht, true_and] at hnt
      exact dite_eq_right fun h ↦ hnt h.2]
  simp only [preLieBox, Finset.sum_product]; refine LinearMap.ext fun c ↦ ?_
  simp only [rawConvProd, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  split_ifs with him
  · simp only [rawConvProdTerm, LinearMap.comp_apply]
    have hinner : rawConvProd C P q α β (m + 1) ∘ₗ (C.grading (m + 1)).koszulTwist r =
        ∑ a ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
          (if ha : a ≤ m + 1 ∧ j ≤ a then
            rawConvProdTerm C P q α β a (m + 1 - a) (by omega) ⟨j, by omega⟩ else 0) ∘ₗ
            (C.grading (m + 1)).koszulTwist r := by
      rw [rawConvProd_range_extend C P q α β (N := k + 2) (by omega)]
      ext x; simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [hinner, tensorMap_sum_left, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [tensorMap_sum_left, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [preLieTermL]; split_ifs with haj hc
    · simp only [LinearMap.comp_apply]
    · omega
    · omega
    · simp only [LinearMap.zero_comp, TensorProduct.map_zero_left, LinearMap.zero_apply, map_zero]
  · simp only [LinearMap.zero_apply]; symm
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [preLieTermL]; split_ifs with hc <;> [omega; rfl]

private theorem preLie_expandR (q r : ℤ) (α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    rawConvProd C P (q + r) α (rawConvProd C P r β γ) k =
      ∑ t ∈ (preLieBox k).filter (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ k - t.1 ∧ t.2.2.2 ≤ t.2.2.1),
        preLieTermR C P q r α β γ k t := by
  rw [show ∑ t ∈ (preLieBox k).filter
        (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ k - t.1 ∧ t.2.2.2 ≤ t.2.2.1),
        preLieTermR C P q r α β γ k t = ∑ t ∈ preLieBox k, preLieTermR C P q r α β γ k t from
    Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnt ↦ by
      simp only [Finset.mem_filter, ht, true_and] at hnt
      exact dite_eq_right fun h ↦ hnt h.2]
  simp only [preLieBox, Finset.sum_product]; refine LinearMap.ext fun c ↦ ?_
  simp only [rawConvProd, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  split_ifs with hia
  · simp only [rawConvProdTerm, LinearMap.comp_apply]
    rw [rawConvProd_range_extend C P r β γ (N := k + 2) (by omega),
      tensorMap_sum_right, map_sum, map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [tensorMap_sum_right, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [preLieTermR]; split_ifs with hbj hc
    · simp only [LinearMap.comp_apply]
    · omega
    · omega
    · simp only [TensorProduct.map_zero_right, LinearMap.zero_apply, map_zero]
  · simp only [LinearMap.zero_apply]; symm
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [preLieTermR]; split_ifs with hc <;> [omega; rfl]

private theorem preLie_nested_eq (q r : ℤ) (α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n) (k : ℕ) :
    ∑ t ∈ ((preLieBox k).filter (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 + 1 ∧
      t.2.2.2 ≤ t.2.2.1)).filter
        (fun t ↦ t.2.2.2 ≤ t.2.1 ∧ t.2.1 < t.2.2.2 + (t.1 + 1 - t.2.2.1)),
      preLieTermL C P q r α β γ k t =
    ∑ t ∈ (preLieBox k).filter (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ k - t.1 ∧ t.2.2.2 ≤ t.2.2.1),
      preLieTermR C P q r α β γ k t := by
  refine Finset.sum_bij (fun t _ ↦ (t.2.2.1, t.2.2.2, t.1 - t.2.2.1, t.2.1 - t.2.2.2)) ?_ ?_ ?_ ?_
  · intro t ht; simp only [preLieBox, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at ht ⊢; omega
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht₁ ht₂
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  · rintro ⟨a, i, b, j⟩ hs
    simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hs
    refine ⟨(a + b, i + j, a, i), ?_, ?_⟩
    · simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · simp only [Prod.mk.injEq]; exact ⟨trivial, trivial, by omega, by omega⟩
  · intro t ht; simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    dsimp only [preLieTermL, preLieTermR]; split_ifs with hL hR
    · exact rawConvProdTerm_seq C P (k := k) (m := t.1) (b₁ := t.1 + 1 - t.2.2.1) (c₁ := k - t.1)
        (c₂ := k - t.2.2.1 - (t.1 - t.2.2.1)) (n₂ := k - t.2.2.1)
        t.2.2.1 (t.1 - t.2.2.1) (k - t.1) (by omega) (by omega) rfl (by omega) (by omega)
        (by omega) (by omega) ⟨t.2.2.2, by omega⟩ ⟨t.2.1 - t.2.2.2, by omega⟩ (iL := t.2.1)
        (show t.2.1 = t.2.2.2 + (t.2.1 - t.2.2.2) by omega)
    · omega
    · omega
    · rfl

private theorem preLie_par_eq {q r : ℤ} {α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hβ : ∀ n, TauCeti.LinearMap.IsHomogeneous (β n) (C.grading n).piece (P.grading n).piece q)
    (hγ : ∀ n, TauCeti.LinearMap.IsHomogeneous (γ n) (C.grading n).piece (P.grading n).piece r)
    (k : ℕ) :
    ∑ t ∈ ((preLieBox k).filter (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 + 1 ∧
      t.2.2.2 ≤ t.2.2.1)).filter (fun t ↦ t.2.1 < t.2.2.2),
      preLieTermL C P q r α β γ k t =
    (((q * r).negOnePow : ℤ) : R) •
      ∑ t ∈ ((preLieBox k).filter
          (fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1)).filter
          (fun t ↦ t.2.2.2 + (t.1 + 1 - t.2.2.1) ≤ t.2.1),
        preLieTermL C P r q α γ β k t := by
  rw [Finset.smul_sum]
  refine Finset.sum_bij (fun t _ ↦ (t.2.2.1 - 1 + (k - t.1), t.2.2.2 - 1 + (k - t.1),
    t.2.2.1, t.2.1)) ?_ ?_ ?_ ?_
  · intro t ht; simp only [preLieBox, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at ht ⊢; omega
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht₁ ht₂
    simp only [Prod.mk.injEq] at hEq
    exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  · rintro ⟨m, i, a, j⟩ ht
    simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    refine ⟨(a - 1 + (k - m), j, a, i - (m + 1 - a) + 1), ?_, ?_⟩
    · simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, trivial⟩
  · intro t ht; simp only [preLieBox, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    dsimp only [preLieTermL]; split_ifs with hL hR
    · exact rawConvProdTerm_par C P hβ hγ (k := k) (m₁ := t.1) (m₂ := t.2.2.1 - 1 + (k - t.1))
        (a₁ := t.2.2.1) (b₁ := t.1 + 1 - t.2.2.1) (b₂ := k - (t.2.2.1 - 1 + (k - t.1)))
        (c₁ := k - t.1) (c₂ := t.2.2.1 - 1 + (k - t.1) + 1 - t.2.2.1)
        (t.2.2.1 - 1) (t.1 + 1 - t.2.2.1) (k - t.1) (by omega) (by omega) (by omega) rfl (by omega)
        rfl (by omega) (by omega) (by omega) ⟨t.2.1, by omega⟩ ⟨t.2.2.2, by omega⟩
        (show t.2.1 < t.2.2.2 by omega)
    · omega
    · omega
    · simp

/-- The graded pre-Lie identity for the raw operadic convolution product. -/
theorem rawConvProd_preLie {q r : ℤ} {α β γ : ∀ n, C.Coop n →ₗ[R] P.Op n}
    (hβ : ∀ n, TauCeti.LinearMap.IsHomogeneous (β n) (C.grading n).piece (P.grading n).piece q)
    (hγ : ∀ n, TauCeti.LinearMap.IsHomogeneous (γ n) (C.grading n).piece (P.grading n).piece r)
    (k : ℕ) :
    rawConvProd C P r (rawConvProd C P q α β) γ k -
      rawConvProd C P (q + r) α (rawConvProd C P r β γ) k =
    (((q * r).negOnePow : ℤ) : R) •
      (rawConvProd C P q (rawConvProd C P r α γ) β k -
        rawConvProd C P (r + q) α (rawConvProd C P q γ β) k) := by
  let domL := (preLieBox k).filter fun t ↦ t.2.1 ≤ t.1 ∧ t.2.2.1 ≤ t.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1
  have hsplit : ∀ f : ℕ × ℕ × ℕ × ℕ → (C.Coop k →ₗ[R] P.Op k),
      (∑ t ∈ domL, f t) =
        (∑ t ∈ domL.filter (fun t ↦ t.2.2.2 ≤ t.2.1 ∧ t.2.1 < t.2.2.2 + (t.1 + 1 - t.2.2.1)), f t)
        + (∑ t ∈ domL.filter (fun t ↦ t.2.1 < t.2.2.2), f t)
        + (∑ t ∈ domL.filter (fun t ↦ t.2.2.2 + (t.1 + 1 - t.2.2.1) ≤ t.2.1), f t) := by
    intro f
    let P₁ : ℕ × ℕ × ℕ × ℕ → Prop :=
      fun t ↦ t.2.2.2 ≤ t.2.1 ∧ t.2.1 < t.2.2.2 + (t.1 + 1 - t.2.2.1)
    have h1 := Finset.sum_filter_add_sum_filter_not domL P₁ f
    have h2 := Finset.sum_filter_add_sum_filter_not (domL.filter fun t ↦ ¬P₁ t)
      (fun t ↦ t.2.1 < t.2.2.2) f
    have hfl : (domL.filter fun t ↦ ¬P₁ t).filter (fun t ↦ t.2.1 < t.2.2.2) =
        domL.filter (fun t ↦ t.2.1 < t.2.2.2) := by
      ext t; simp only [Finset.mem_filter, P₁]
      exact ⟨fun ⟨⟨ht, _⟩, h⟩ ↦ ⟨ht, h⟩, fun ⟨ht, h⟩ ↦ ⟨⟨ht, by omega⟩, h⟩⟩
    have hfr : (domL.filter fun t ↦ ¬P₁ t).filter (fun t ↦ ¬t.2.1 < t.2.2.2) =
        domL.filter (fun t ↦ t.2.2.2 + (t.1 + 1 - t.2.2.1) ≤ t.2.1) := by
      ext t; simp only [Finset.mem_filter, P₁]
      refine ⟨fun ⟨⟨ht, h1⟩, h2⟩ ↦ ⟨ht, by omega⟩, fun ⟨ht, h⟩ ↦ ?_⟩
      have hlt : t.2.2.1 ≤ t.1 + 1 := (Finset.mem_filter.mp ht).2.2.1
      exact ⟨⟨ht, by omega⟩, by omega⟩
    rw [← h1, ← h2, hfl, hfr, add_assoc]
  have hPar2 :
      (∑ t ∈ domL.filter (fun t ↦ t.2.2.2 + (t.1 + 1 - t.2.2.1) ≤ t.2.1),
        preLieTermL C P q r α β γ k t) =
      (((q * r).negOnePow : ℤ) : R) •
        ∑ t ∈ domL.filter (fun t ↦ t.2.1 < t.2.2.2), preLieTermL C P r q α γ β k t := by
    rw [preLie_par_eq C P (α := α) hγ hβ k, smul_smul, ← Int.cast_mul, ← Units.val_mul,
      mul_comm r q, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, Units.val_one,
      Int.cast_one, one_smul]
  rw [preLie_expandL, preLie_expandR, preLie_expandL, preLie_expandR, hsplit, hsplit,
    preLie_nested_eq, preLie_nested_eq, add_assoc, add_assoc, add_sub_cancel_left,
    add_sub_cancel_left, preLie_par_eq C P (α := α) hβ hγ k, hPar2, ← smul_add, add_comm]

/-- Degree-`p` homogeneous collections of linear maps `C → P`. -/
@[expose] def OperadConvPiece (p : ℤ) : Submodule R (∀ n, C.Coop n →ₗ[R] P.Op n) where
  carrier := { α | ∀ n,
    TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece p }
  zero_mem' := fun _ ↦ TauCeti.LinearMap.isHomogeneous_zero _ _ _
  add_mem' := fun hα hβ n ↦ (hα n).add (hβ n)
  smul_mem' := fun c _ hα n ↦ (hα n).smul c

@[simp] theorem mem_operadConvPiece_iff (p : ℤ) (α : ∀ n, C.Coop n →ₗ[R] P.Op n) :
    α ∈ OperadConvPiece C P p ↔
      ∀ n, TauCeti.LinearMap.IsHomogeneous (α n) (C.grading n).piece (P.grading n).piece p := by
  exact Iff.rfl

/-- The operadic convolution graded module `⨁ p : ℤ, OperadConvPiece C P p`. -/
abbrev OperadConv := ⨁ p : ℤ, OperadConvPiece C P p

namespace OperadConv

/-- Inclusion of a degree-`p` homogeneous collection into `OperadConv C P`. -/
@[expose] def of (p : ℤ) : OperadConvPiece C P p →ₗ[R] OperadConv C P :=
  DirectSum.lof R ℤ (fun q ↦ OperadConvPiece C P q) p

theorem of_def (p : ℤ) :
    of C P p = DirectSum.lof R ℤ (fun q ↦ OperadConvPiece C P q) p := by rfl

/-- The degree-`p` homogeneous submodule of `OperadConv C P`. -/
@[expose] def piece (p : ℤ) : Submodule R (OperadConv C P) := LinearMap.range (of C P p)

theorem piece_def (p : ℤ) : piece C P p = LinearMap.range (of C P p) := by rfl

@[simp] theorem mem_piece_iff (p : ℤ) (x : OperadConv C P) :
    x ∈ piece C P p ↔ ∃ α : OperadConvPiece C P p, of C P p α = x := by
  exact Iff.rfl

@[simp] theorem of_inj {p : ℤ} {α β : OperadConvPiece C P p} :
    of C P p α = of C P p β ↔ α = β :=
  (DirectSum.of_injective p).eq_iff

@[simp] theorem of_eq_zero_iff {p : ℤ} {α : OperadConvPiece C P p} :
    of C P p α = 0 ↔ α = 0 := by
  rw [← map_zero (of C P p), of_inj]

/-- The canonical internal `ℤ`-grading of `OperadConv C P`. -/
noncomputable def grading : TauCeti.InternalGrading R (OperadConv C P) ℤ where
  piece := piece C P
  isInternal := TauCeti.DirectSum.isInternal_of_lof
    (e := fun p ↦ LinearEquiv.ofInjective (of C P p) (DirectSum.of_injective p))
    (E := LinearEquiv.refl R (OperadConv C P)) (fun _ _ ↦ rfl)

@[simp] theorem grading_piece : (grading C P).piece = piece C P := by rfl

theorem of_mem_piece (p : ℤ) (α : OperadConvPiece C P p) : of C P p α ∈ piece C P p := ⟨α, rfl⟩

/-- The bilinear convolution pre-Lie product `⋆` on `OperadConv C P`. -/
noncomputable def convProd : OperadConv C P →ₗ[R] OperadConv C P →ₗ[R] OperadConv C P :=
  DirectSum.toModule R ℤ (OperadConv C P →ₗ[R] OperadConv C P) fun p ↦
    LinearMap.flip (DirectSum.toModule R ℤ (OperadConvPiece C P p →ₗ[R] OperadConv C P) fun q ↦
      (LinearMap.mk₂ R (fun (α : OperadConvPiece C P p) (β : OperadConvPiece C P q) ↦
          of C P (p + q) ⟨rawConvProd C P q α.1 β.1, rawConvProd_homogeneous C P α.2 β.2⟩)
        (fun α₁ α₂ β ↦ by
          rw [← map_add]; congr 1; ext k x
          exact LinearMap.congr_fun (rawConvProd_add_left C P q α₁.1 α₂.1 β.1 k) x)
        (fun r α β ↦ by
          rw [← map_smul]; congr 1; ext k x
          exact LinearMap.congr_fun (rawConvProd_smul_left C P q r α.1 β.1 k) x)
        (fun α β₁ β₂ ↦ by
          rw [← map_add]; congr 1; ext k x
          exact LinearMap.congr_fun (rawConvProd_add_right C P q α.1 β₁.1 β₂.1 k) x)
        (fun r α β ↦ by
          rw [← map_smul]; congr 1; ext k x
          exact LinearMap.congr_fun (rawConvProd_smul_right C P q r α.1 β.1 k) x)).flip)

@[simp] theorem convProd_of {p q : ℤ} (α : OperadConvPiece C P p) (β : OperadConvPiece C P q) :
    convProd C P (of C P p α) (of C P q β) =
      of C P (p + q) ⟨rawConvProd C P q α.1 β.1, rawConvProd_homogeneous C P α.2 β.2⟩ := by
  simp only [convProd, of, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply]

/-- The convolution differential `∂` on `OperadConv C P`. -/
noncomputable def diff : OperadConv C P →ₗ[R] OperadConv C P :=
  DirectSum.toModule R ℤ (OperadConv C P) fun p ↦
    { toFun := fun α ↦ of C P (p + 1) ⟨rawConvDiff C P p α.1, rawConvDiff_homogeneous C P α.2⟩
      map_add' := fun _ _ ↦ by
        rw [← map_add]; congr 1; ext k x
        simp only [rawConvDiff, Submodule.coe_add, Pi.add_apply, LinearMap.add_apply,
          LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add, smul_add]; abel
      map_smul' := fun r _ ↦ by
        rw [RingHom.id_apply, ← map_smul]; congr 1; ext k x
        simp only [rawConvDiff, Submodule.coe_smul, Pi.smul_apply, LinearMap.smul_apply,
          LinearMap.sub_apply, LinearMap.comp_apply, map_smul, smul_sub]; rw [smul_comm r] }

@[simp] theorem diff_of {p : ℤ} (α : OperadConvPiece C P p) :
    diff C P (of C P p α) =
      of C P (p + 1) ⟨rawConvDiff C P p α.1, rawConvDiff_homogeneous C P α.2⟩ := by
  simp only [diff, of, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]

/-- The graded commutator bracket `[α, β] = α ⋆ β - (-1)^{|α||β|} β ⋆ α` on `OperadConv C P`. -/
noncomputable def bracket : OperadConv C P →ₗ[R] OperadConv C P →ₗ[R] OperadConv C P :=
  DirectSum.toModule R ℤ (OperadConv C P →ₗ[R] OperadConv C P) fun p ↦
    LinearMap.flip (DirectSum.toModule R ℤ (OperadConvPiece C P p →ₗ[R] OperadConv C P) fun q ↦
      (LinearMap.mk₂ R (fun (α : OperadConvPiece C P p) (β : OperadConvPiece C P q) ↦
          convProd C P (of C P p α) (of C P q β) -
            (((p * q).negOnePow : ℤ) : R) • convProd C P (of C P q β) (of C P p α))
        (fun _ _ _ ↦ by rw [map_add, map_add, LinearMap.add_apply, map_add, smul_add]; abel)
        (fun r _ _ ↦ by
          rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, smul_sub, smul_comm r])
        (fun _ _ _ ↦ by rw [map_add, map_add, map_add, LinearMap.add_apply, smul_add]; abel)
        (fun r _ _ ↦ by
          rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_sub, smul_comm r])).flip)

@[simp] theorem bracket_of {p q : ℤ} (α : OperadConvPiece C P p) (β : OperadConvPiece C P q) :
    bracket C P (of C P p α) (of C P q β) =
      convProd C P (of C P p α) (of C P q β) -
        (((p * q).negOnePow : ℤ) : R) • convProd C P (of C P q β) (of C P p α) := by
  simp only [bracket, of, DirectSum.toModule_lof, LinearMap.flip_apply, LinearMap.mk₂_apply]

private theorem of_cast {d₁ d₂ : ℤ} (h : d₁ = d₂) (u : OperadConvPiece C P d₁) :
    of C P d₁ u = of C P d₂ ⟨u.1, h ▸ u.2⟩ := by subst h; rfl

/-- The convolution differential squares to zero. -/
theorem diff_sq (x : OperadConv C P) : diff C P (diff C P x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of p α =>
    change diff C P (diff C P (of C P p α)) = 0; rw [diff_of, diff_of]
    have h0 : (⟨rawConvDiff C P (p + 1) (rawConvDiff C P p α.1),
        rawConvDiff_homogeneous C P (rawConvDiff_homogeneous C P α.2)⟩ :
        OperadConvPiece C P (p + 1 + 1)) = 0 := by
      ext k x; exact LinearMap.congr_fun (rawConvDiff_sq C P p α.1 k) x
    rw [h0, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- Graded Leibniz rule for `diff` with respect to the convolution product `⋆`. -/
theorem diff_leibniz_convProd {p : ℤ} {x : OperadConv C P} (hx : x ∈ piece C P p)
    (y : OperadConv C P) :
    diff C P (convProd C P x y) =
      convProd C P (diff C P x) y + p.negOnePow • convProd C P x (diff C P y) := by
  rcases hx with ⟨α, rfl⟩
  induction y using DirectSum.induction_on with
  | zero => simp
  | of q β =>
    change diff C P (convProd C P (of C P p α) (of C P q β)) =
      convProd C P (diff C P (of C P p α)) (of C P q β) +
        p.negOnePow • convProd C P (of C P p α) (diff C P (of C P q β))
    rw [convProd_of, diff_of, diff_of, convProd_of, diff_of, convProd_of]
    rw [of_cast C P (by ring : p + 1 + q = p + q + 1) _,
      of_cast C P (by ring : p + (q + 1) = p + q + 1) _,
      Units.smul_def, ← Int.cast_smul_eq_zsmul R, ← map_smul, ← map_add]
    congr 1; ext k c; exact LinearMap.congr_fun (rawConvProd_leibniz C P α.2 k) c
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]; abel

/-- The graded pre-Lie identity on `OperadConv C P`. -/
theorem preLie {p q r : ℤ} {x y z : OperadConv C P}
    (hx : x ∈ piece C P p) (hy : y ∈ piece C P q) (hz : z ∈ piece C P r) :
    convProd C P (convProd C P x y) z - convProd C P x (convProd C P y z) =
      (q * r).negOnePow •
        (convProd C P (convProd C P x z) y - convProd C P x (convProd C P z y)) := by
  rcases hx with ⟨α, rfl⟩; rcases hy with ⟨β, rfl⟩; rcases hz with ⟨γ, rfl⟩
  simp only [convProd_of]
  rw [of_cast C P (add_assoc p q r).symm _, of_cast C P (by ring : p + r + q = p + q + r) _,
    of_cast C P (by ring : p + (r + q) = p + q + r) _, ← map_sub, ← map_sub, Units.smul_def,
    ← Int.cast_smul_eq_zsmul R, ← map_smul]
  congr 1; ext k c; exact LinearMap.congr_fun (rawConvProd_preLie C P β.2 γ.2 k) c

private theorem convProd_mem_piece {a b : ℤ} {u v : OperadConv C P}
    (hu : u ∈ piece C P a) (hv : v ∈ piece C P b) : convProd C P u v ∈ piece C P (a + b) := by
  rcases hu with ⟨α, rfl⟩; rcases hv with ⟨β, rfl⟩; rw [convProd_of]; exact of_mem_piece C P _ _

private theorem bracket_eq_sub {a b : ℤ} {u v : OperadConv C P}
    (hu : u ∈ piece C P a) (hv : v ∈ piece C P b) :
    bracket C P u v = convProd C P u v - (a * b).negOnePow • convProd C P v u := by
  rcases hu with ⟨α, rfl⟩; rcases hv with ⟨β, rfl⟩
  rw [bracket_of, Units.smul_def, ← Int.cast_smul_eq_zsmul R]

private theorem bracket_mem_piece {a b : ℤ} {u v : OperadConv C P}
    (hu : u ∈ piece C P a) (hv : v ∈ piece C P b) : bracket C P u v ∈ piece C P (a + b) := by
  rw [bracket_eq_sub C P hu hv]
  exact sub_mem (convProd_mem_piece C P hu hv)
    (Submodule.smul_of_tower_mem _ _ (by rw [add_comm a b]; exact convProd_mem_piece C P hv hu))

private theorem bracket_jacobi {p q r : ℤ} {x y z : OperadConv C P}
    (hx : x ∈ piece C P p) (hy : y ∈ piece C P q) (hz : z ∈ piece C P r) :
    bracket C P x (bracket C P y z) =
      bracket C P (bracket C P x y) z + (p * q).negOnePow • bracket C P y (bracket C P x z) := by
  rw [bracket_eq_sub C P hx (bracket_mem_piece C P hy hz), bracket_eq_sub C P hy hz,
    bracket_eq_sub C P (bracket_mem_piece C P hx hy) hz, bracket_eq_sub C P hx hy,
    bracket_eq_sub C P hy (bracket_mem_piece C P hx hz), bracket_eq_sub C P hx hz]
  simp only [map_sub, LinearMap.sub_apply, LinearMap.map_smul_of_tower, LinearMap.smul_apply,
    smul_sub, smul_smul]
  have hs1 : (p * q).negOnePow * (q * (p + r)).negOnePow = (q * r).negOnePow := by
    rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩
  have hs2 : (p * q).negOnePow * ((q * (p + r)).negOnePow * (p * r).negOnePow) =
      ((p + q) * r).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p * q, by ring⟩
  have hs3 : (p * q).negOnePow * (p * r).negOnePow = (p * (q + r)).negOnePow := by
    rw [← Int.negOnePow_add, mul_add]
  have hs4 : (p * (q + r)).negOnePow * (q * r).negOnePow =
      ((p + q) * r).negOnePow * (p * q).negOnePow := by
    rw [← Int.negOnePow_add, ← Int.negOnePow_add]; congr 1; ring
  let A (u v w : OperadConv C P) :=
    convProd C P (convProd C P u v) w - convProd C P u (convProd C P v w)
  have hgoal : (A x y z - (q * r).negOnePow • A x z y) -
      (p * q).negOnePow • (A y x z - (p * r).negOnePow • A y z x) +
      ((p + q) * r).negOnePow • (A z x y - (p * q).negOnePow • A z y x) = 0 := by
    simp only [A, preLie C P hx hy hz, preLie C P hy hx hz, preLie C P hz hx hy,
      sub_self, smul_zero, add_zero]
  simp only [A, smul_sub, smul_smul, hs3] at hgoal
  rw [hs1, hs2, hs3, hs4, ← sub_eq_zero, ← neg_eq_zero.mpr hgoal]; abel

private theorem bracket_leibniz {p : ℤ} {x : OperadConv C P} (hx : x ∈ piece C P p)
    (y : OperadConv C P) :
    diff C P (bracket C P x y) =
      bracket C P (diff C P x) y + p.negOnePow • bracket C P x (diff C P y) := by
  rcases hx with ⟨α, rfl⟩
  induction y using DirectSum.induction_on with
  | zero => simp
  | of q β =>
    change diff C P (bracket C P (of C P p α) (of C P q β)) =
      bracket C P (diff C P (of C P p α)) (of C P q β) +
        p.negOnePow • bracket C P (of C P p α) (diff C P (of C P q β))
    have hpx := of_mem_piece C P p α; have hqy := of_mem_piece C P q β
    have hdpx : diff C P (of C P p α) ∈ piece C P (p + 1) := by
      rw [diff_of]; exact of_mem_piece C P _ _
    have hdqy : diff C P (of C P q β) ∈ piece C P (q + 1) := by
      rw [diff_of]; exact of_mem_piece C P _ _
    rw [bracket_eq_sub C P hpx hqy, bracket_eq_sub C P hdpx hqy, bracket_eq_sub C P hpx hdqy,
      map_sub, LinearMap.map_smul_of_tower, diff_leibniz_convProd C P hpx (of C P q β),
      diff_leibniz_convProd C P hqy (of C P p α)]
    simp only [smul_add, smul_sub, smul_smul]
    have hA : (p * q).negOnePow * q.negOnePow = ((p + 1) * q).negOnePow := by
      rw [← Int.negOnePow_add, add_mul, one_mul]
    have hB : p.negOnePow * (p * (q + 1)).negOnePow = (p * q).negOnePow := by
      rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨p, by ring⟩
    rw [hA, hB]; abel
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]; abel

/-- The convolution bracket forms a differential graded Lie algebra of degree `0` on
`OperadConv C P`. -/
theorem isDGLieAlgebra :
    TauCeti.IsDGLieAlgebra (piece C P) 0 (bracket C P) (diff C P) where
  bracket_mem := fun _ _ _ _ hx hy ↦ by rw [add_zero]; exact bracket_mem_piece C P hx hy
  skew := fun p q x y hx hy ↦ by
    simp only [add_zero]
    rw [bracket_eq_sub C P hx hy, bracket_eq_sub C P hy hx, smul_sub, smul_smul, mul_comm q p,
      ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, one_smul, neg_sub]
  jacobi := fun _ _ _ _ _ _ hx hy hz ↦ by simp only [add_zero]; exact bracket_jacobi C P hx hy hz
  map_mem := fun p _ hx ↦ by rcases hx with ⟨α, rfl⟩; rw [diff_of]; exact of_mem_piece C P _ _
  sq_zero := diff_sq C P
  leibniz := fun _ _ hx y ↦ by simp only [add_zero]; exact bracket_leibniz C P hx y

end OperadConv

end Convolution

end CategoryTheory.Operad
