module

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Analysis.Fourier.RectangularDFT
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Finset.Sort
import TauCeti.Data.ZMod.FinEquiv

/-!
# Three-Dimensional Discrete Fourier Transform, Unitary Inversion, and Top-$K$ Truncation

3D DFT on `ZMod N₁ × ZMod N₂ × ZMod N₃` (`[NeZero N₁] [NeZero N₂] [NeZero N₃]`):
* `ZMod.tensor3DIndexEquiv`, `ZMod.tensor3DEquiv`: tensor index reshaping and $\ell^2$ preservation.
* `ZMod.dft3D`: $\mathbb{C}$-linear 3D DFT with inverse, `dft2D`/`dft` factorization, conjugate
  symmetry, and 3D Parseval–Plancherel.
* `ZMod.unitaryDFT3D`, `ZMod.unitaryIDFT3D`: unitary 3D DFT pair with mutual inversion and exact
  Parseval preservation.
* `Finset.topKSupport`, `Finset.sum_norm_sq_topKSupport_le`, `ZMod.unitaryDFT3D_topK_optimal`,
  `ZMod.exists_nontrivial_unitaryDFT3D_topK_fin2`: hard-thresholding optimality and witness.
-/

public section
open scoped BigOperators ZMod

namespace Finset
section TopKSupport
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [SeminormedAddCommGroup E]

/-- Squared $\ell^2$ truncation error of masking `f : ι → E` to `S : Finset ι`. -/
theorem sum_norm_sq_sub_mask_eq (f : ι → E) (S : Finset ι) :
    ∑ q : ι, ‖f q - (if q ∈ S then f q else 0)‖ ^ 2 =
      (∑ q : ι, ‖f q‖ ^ 2) - ∑ q ∈ S, ‖f q‖ ^ 2 := by
  rw [show ∑ q : ι, ‖f q - (if q ∈ S then f q else 0)‖ ^ 2 =
      ∑ q : ι, (‖f q‖ ^ 2 - if q ∈ S then ‖f q‖ ^ 2 else 0) from
    Finset.sum_congr rfl fun q _ ↦ by by_cases hq : q ∈ S <;> simp [hq],
    Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]

/-- Squared $\ell^2$ truncation error of masking `f : ι → E` to `S : Finset ι` over `Sᶜ`. -/
theorem sum_norm_sq_sub_mask_eq_compl (f : ι → E) (S : Finset ι) :
    ∑ q : ι, ‖f q - (if q ∈ S then f q else 0)‖ ^ 2 = ∑ q ∈ Sᶜ, ‖f q‖ ^ 2 := by
  rw [sum_norm_sq_sub_mask_eq, ← Finset.sum_compl_add_sum S (fun q ↦ ‖f q‖ ^ 2),
    add_sub_cancel_right]

private def normRankRel {n : ℕ} (g : Fin n → E) (i j : Fin n) : Prop :=
  ‖g j‖ < ‖g i‖ ∨ (‖g j‖ = ‖g i‖ ∧ i ≤ j)

private instance instIsTransNormRankRel {n : ℕ} (g : Fin n → E) :
    IsTrans (Fin n) (normRankRel g) :=
  ⟨fun _ _ _ hij hjk ↦ by
    rcases hij with h | ⟨h₁, h₂⟩ <;> rcases hjk with k | ⟨k₁, k₂⟩
    · exact Or.inl (lt_trans k h)
    · exact Or.inl (k₁ ▸ h)
    · exact Or.inl (h₁ ▸ k)
    · exact Or.inr ⟨k₁.trans h₁, le_trans h₂ k₂⟩⟩

private instance instAntisymmNormRankRel {n : ℕ} (g : Fin n → E) :
    Std.Antisymm (normRankRel g) :=
  ⟨fun _ _ hij hji ↦ by
    rcases hij with h | ⟨h₁, h₂⟩ <;> rcases hji with k | ⟨k₁, k₂⟩
    · exact absurd (lt_trans h k) (lt_irrefl _)
    · exact absurd (k₁ ▸ h) (lt_irrefl _)
    · exact absurd (h₁ ▸ k) (lt_irrefl _)
    · exact le_antisymm h₂ k₂⟩

private instance instTotalNormRankRel {n : ℕ} (g : Fin n → E) : Std.Total (normRankRel g) :=
  ⟨fun i j ↦ (lt_trichotomy ‖g j‖ ‖g i‖).elim (Or.inl ∘ Or.inl) fun h ↦ h.elim
    (fun heq ↦ (le_total i j).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
      (fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩))) (Or.inr ∘ Or.inl)⟩

/-- Canonical $K$-element (or `|ι|`-element if `|ι| ≤ K`) norm-maximizing support via `sort`. -/
noncomputable def topKSupport (K : ℕ) (f : ι → E) : Finset ι :=
  let e := Fintype.equivFin ι; let r := normRankRel (f ∘ e.symm)
  let _ : DecidableRel r := Classical.decRel r
  (((Finset.univ : Finset (Fin (Fintype.card ι))).sort r).take K |>.map e.symm).toFinset

private lemma card_topKSupport_eq_min (K : ℕ) (f : ι → E) :
    (topKSupport K f).card = min K (Fintype.card ι) := by
  classical
  let e := Fintype.equivFin ι
  let L := ((Finset.univ : Finset (Fin (Fintype.card ι))).sort (normRankRel (f ∘ e.symm))).take K
  change (L.map e.symm).toFinset.card = min K (Fintype.card ι)
  rw [List.toFinset_card_of_nodup
      (((Finset.sort_nodup _ _).sublist (List.take_sublist _ _)).map e.symm.injective),
    List.length_map, List.length_take, Finset.length_sort, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `Finset.topKSupport K f` is at most `K`. -/
theorem card_topKSupport_le (K : ℕ) (f : ι → E) : (topKSupport K f).card ≤ K := by
  rw [card_topKSupport_eq_min]; exact min_le_left K _

/-- Every coordinate inside `Finset.topKSupport K f` has norm at least every coordinate outside. -/
theorem norm_le_norm_of_mem_topKSupport {K : ℕ} {f : ι → E} {x y : ι}
    (hx : x ∈ topKSupport K f) (hy : y ∉ topKSupport K f) : ‖f y‖ ≤ ‖f x‖ := by
  classical
  let e := Fintype.equivFin ι; let r := normRankRel (f ∘ e.symm)
  let S := (Finset.univ : Finset (Fin (Fintype.card ι))).sort r
  have hx' : e x ∈ S.take K := by
    change x ∈ ((S.take K).map e.symm).toFinset at hx
    rw [List.mem_toFinset, List.mem_map] at hx; rcases hx with ⟨i, hi, hix⟩; simpa [← hix] using hi
  have hy' : e y ∉ S.take K := fun hmem ↦ hy <| by
    change y ∈ ((S.take K).map e.symm).toFinset
    rw [List.mem_toFinset, List.mem_map]; exact ⟨e y, hmem, e.symm_apply_apply y⟩
  have hy_drop : e y ∈ S.drop K := (List.mem_append.mp (by
    rw [List.take_append_drop, Finset.mem_sort]; exact Finset.mem_univ _)).resolve_left hy'
  have hpair : (S.take K ++ S.drop K).Pairwise r := by
    rw [List.take_append_drop]; exact Finset.pairwise_sort _ r
  rcases (List.pairwise_append.mp hpair).2.2 (e x) hx' (e y) hy_drop with hlt | ⟨heq, _⟩
  · simpa [Function.comp_apply, e.symm_apply_apply] using hlt.le
  · simpa [Function.comp_apply, e.symm_apply_apply] using heq.le

/-- Any `min K |ι|`-element finset strictly dominating its complement equals `topKSupport K f`. -/
theorem topKSupport_eq_of_strict {K : ℕ} {f : ι → E} {T : Finset ι}
    (hcard : T.card = min K (Fintype.card ι))
    (hdom : ∀ x ∈ T, ∀ y ∉ T, ‖f y‖ < ‖f x‖) : topKSupport K f = T := by
  have hcard' : (topKSupport K f).card = T.card := by rw [card_topKSupport_eq_min, hcard]
  suffices hsub : T ⊆ topKSupport K f from (Finset.eq_of_subset_of_card_le hsub hcard'.le).symm
  by_contra hnsub; rcases Finset.not_subset.mp hnsub with ⟨x, hxT, hxnot⟩
  have hnsub2 : ¬ topKSupport K f ⊆ T := fun hsub2 ↦
    hxnot (Finset.eq_of_subset_of_card_le hsub2 hcard'.symm.le ▸ hxT)
  rcases Finset.not_subset.mp hnsub2 with ⟨y, hyTop, hynot⟩
  exact absurd (lt_of_le_of_lt (norm_le_norm_of_mem_topKSupport hyTop hxnot) (hdom x hxT y hynot))
    (lt_irrefl _)

/-- Hard-thresholding optimality: `Finset.topKSupport K f` minimizes the squared $\ell^2$
truncation error among all masks `S : Finset ι` of cardinality at most `K`. -/
theorem sum_norm_sq_topKSupport_le {K : ℕ} (f : ι → E) {S : Finset ι} (hS : S.card ≤ K) :
    ∑ q : ι, ‖f q - (if q ∈ topKSupport K f then f q else 0)‖ ^ 2 ≤
      ∑ q : ι, ‖f q - (if q ∈ S then f q else 0)‖ ^ 2 := by
  rw [sum_norm_sq_sub_mask_eq, sum_norm_sq_sub_mask_eq, sub_le_sub_iff_left]
  set T := topKSupport K f
  have hcard_ST : (S \ T).card ≤ (T \ S).card := by
    rcases le_or_gt (Fintype.card ι) K with hK | hK
    · have hTuniv : T = Finset.univ :=
        Finset.eq_univ_of_card T (by rw [card_topKSupport_eq_min, min_eq_right hK])
      rw [hTuniv, show S \ Finset.univ = ∅ by ext x; simp, Finset.card_empty]; exact Nat.zero_le _
    · have hTcard : T.card = K := by rw [card_topKSupport_eq_min, min_eq_left hK.le]
      have h1 := Finset.card_sdiff_add_card_inter S T
      have h2 := Finset.card_sdiff_add_card_inter T S; rw [Finset.inter_comm T S] at h2; omega
  have hsdiff : ∑ q ∈ S \ T, ‖f q‖ ^ 2 ≤ ∑ q ∈ T \ S, ‖f q‖ ^ 2 := by
    by_cases hne : (S \ T).Nonempty
    · have hne' : (T \ S).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hne) hcard_ST)
      obtain ⟨y₀, hy₀, hy₀max⟩ := Finset.exists_max_image (S \ T) (fun q ↦ ‖f q‖ ^ 2) hne
      obtain ⟨x₀, hx₀, hx₀min⟩ := Finset.exists_min_image (T \ S) (fun q ↦ ‖f q‖ ^ 2) hne'
      have hmid : ‖f y₀‖ ^ 2 ≤ ‖f x₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_norm_of_mem_topKSupport (Finset.mem_sdiff.mp hx₀).1 (Finset.mem_sdiff.mp hy₀).2) 2
      calc ∑ q ∈ S \ T, ‖f q‖ ^ 2 ≤ ((S \ T).card : ℝ) * ‖f y₀‖ ^ 2 := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun q hq ↦ hy₀max q hq
        _ ≤ ((T \ S).card : ℝ) * ‖f y₀‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_ST) (sq_nonneg _)
        _ ≤ ((T \ S).card : ℝ) * ‖f x₀‖ ^ 2 := mul_le_mul_of_nonneg_left hmid (Nat.cast_nonneg _)
        _ ≤ ∑ q ∈ T \ S, ‖f q‖ ^ 2 := by
            rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum fun q hq ↦ hx₀min q hq
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)),
    show S \ (S ∩ T) = S \ T by ext x; simp,
    ← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := S)),
    show T \ (T ∩ S) = T \ S by ext x; simp, Finset.inter_comm T S]
  exact add_le_add hsdiff le_rfl

end TopKSupport
end Finset

namespace ZMod

/-! ### Tensor Product Indexing and Linear Reshaping -/

section TensorReshape
variable (N₁ N₂ N₃ : ℕ) [NeZero N₁] [NeZero N₂] [NeZero N₃]

/-- Canonical equivalence between `Fin (N₁ * N₂ * N₃)` and `ZMod N₁ × ZMod N₂ × ZMod N₃`. -/
noncomputable def tensor3DIndexEquiv : Fin (N₁ * N₂ * N₃) ≃ ZMod N₁ × ZMod N₂ × ZMod N₃ :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin N₃))).trans
    ((Equiv.prodAssoc (Fin N₁) (Fin N₂) (Fin N₃)).trans (Equiv.prodCongr (ZMod.finEquiv N₁).toEquiv
      (Equiv.prodCongr (ZMod.finEquiv N₂).toEquiv (ZMod.finEquiv N₃).toEquiv))))

/-- Function-level definitional formula for `ZMod.tensor3DIndexEquiv`. -/
theorem tensor3DIndexEquiv_def :
    (tensor3DIndexEquiv N₁ N₂ N₃ : Fin (N₁ * N₂ * N₃) → ZMod N₁ × ZMod N₂ × ZMod N₃) =
      fun k ↦ (((k.divNat.divNat : ℕ) : ZMod N₁), ((k.divNat.modNat : ℕ) : ZMod N₂),
        ((k.modNat : ℕ) : ZMod N₃)) := by ext k <;> simp [tensor3DIndexEquiv, ZMod.finEquiv_apply]

/-- Pointwise inverse evaluation formula for `ZMod.tensor3DIndexEquiv`. -/
@[simp, grind =]
theorem tensor3DIndexEquiv_symm_apply (q : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    (tensor3DIndexEquiv N₁ N₂ N₃).symm q =
      finProdFinEquiv (finProdFinEquiv ((ZMod.finEquiv N₁).symm q.1,
        (ZMod.finEquiv N₂).symm q.2.1), (ZMod.finEquiv N₃).symm q.2.2) := by rfl

/-- Natural-number index formula for `(ZMod.tensor3DIndexEquiv N₁ N₂ N₃).symm`. -/
theorem tensor3DIndexEquiv_symm_apply_val (q : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    ((tensor3DIndexEquiv N₁ N₂ N₃).symm q : ℕ) = q.2.2.val + N₃ * (q.2.1.val + N₂ * q.1.val) := by
  simp [tensor3DIndexEquiv_symm_apply, finProdFinEquiv, ZMod.finEquiv_symm_apply_val]

/-- $\mathbb{C}$-linear reshaping equivalence between `Fin (N₁ * N₂ * N₃) → E` and
`ZMod N₁ × ZMod N₂ × ZMod N₃ → E`. -/
noncomputable def tensor3DEquiv (E : Type*) [AddCommGroup E] [Module ℂ E] :
    (Fin (N₁ * N₂ * N₃) → E) ≃ₗ[ℂ] (ZMod N₁ × ZMod N₂ × ZMod N₃ → E) where
  toFun x q := x ((tensor3DIndexEquiv N₁ N₂ N₃).symm q)
  invFun X k := X (tensor3DIndexEquiv N₁ N₂ N₃ k)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv x := by ext k; dsimp only; rw [Equiv.symm_apply_apply]
  right_inv X := by ext q; dsimp only; rw [Equiv.apply_symm_apply]

/-- Function-level definitional formula for `ZMod.tensor3DEquiv`. -/
theorem tensor3DEquiv_def (E : Type*) [AddCommGroup E] [Module ℂ E] (x : Fin (N₁ * N₂ * N₃) → E) :
    tensor3DEquiv N₁ N₂ N₃ E x = fun q ↦ x ((tensor3DIndexEquiv N₁ N₂ N₃).symm q) := by rfl

/-- Pointwise evaluation formula for `ZMod.tensor3DEquiv`. -/
@[simp, grind =]
theorem tensor3DEquiv_apply (E : Type*) [AddCommGroup E] [Module ℂ E]
    (x : Fin (N₁ * N₂ * N₃) → E) (q : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    tensor3DEquiv N₁ N₂ N₃ E x q = x ((tensor3DIndexEquiv N₁ N₂ N₃).symm q) := by rfl

/-- Function-level definitional formula for `(ZMod.tensor3DEquiv).symm`. -/
theorem tensor3DEquiv_symm_def (E : Type*) [AddCommGroup E] [Module ℂ E]
    (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    (tensor3DEquiv N₁ N₂ N₃ E).symm X = fun k ↦ X (tensor3DIndexEquiv N₁ N₂ N₃ k) := by rfl

/-- Pointwise inverse evaluation formula for `(ZMod.tensor3DEquiv).symm`. -/
@[simp, grind =]
theorem tensor3DEquiv_symm_apply (E : Type*) [AddCommGroup E] [Module ℂ E]
    (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) (k : Fin (N₁ * N₂ * N₃)) :
    (tensor3DEquiv N₁ N₂ N₃ E).symm X k = X (tensor3DIndexEquiv N₁ N₂ N₃ k) := by rfl

/-- $\ell^2$ energy preservation for `ZMod.tensor3DEquiv`. -/
theorem sum_norm_sq_tensor3DEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x : Fin (N₁ * N₂ * N₃) → E) :
    ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖tensor3DEquiv N₁ N₂ N₃ E x q‖ ^ 2 =
      ∑ k : Fin (N₁ * N₂ * N₃), ‖x k‖ ^ 2 :=
  Fintype.sum_equiv (tensor3DIndexEquiv N₁ N₂ N₃).symm _ _ fun _ ↦ rfl

/-- $\ell^2$ energy preservation for `(ZMod.tensor3DEquiv).symm`. -/
theorem sum_norm_sq_tensor3DEquiv_symm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    ∑ k : Fin (N₁ * N₂ * N₃), ‖(tensor3DEquiv N₁ N₂ N₃ E).symm X k‖ ^ 2 =
      ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖X q‖ ^ 2 :=
  Fintype.sum_equiv (tensor3DIndexEquiv N₁ N₂ N₃) _ _ fun _ ↦ rfl

end TensorReshape

/-! ### Three-Dimensional Discrete Fourier Transform -/

section DFT3D
variable {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]

private lemma star_stdAddChar_aux {N : ℕ} [NeZero N] (a : ZMod N) :
    star (stdAddChar a) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]

section VectorSpace
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private lemma aux_dft3D_eq_dft2D_dft (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E)
    (k₁ : ZMod N₁) (k₂ : ZMod N₂) (k₃ : ZMod N₃) :
    (∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, (stdAddChar (-(p.1 * k₁)) *
        stdAddChar (-(p.2.1 * k₂)) * stdAddChar (-(p.2.2 * k₃))) • X p) =
      dft2D (fun p : ZMod N₁ × ZMod N₂ ↦ 𝓕 (fun n₃ ↦ X (p.1, p.2, n₃)) k₃) (k₁, k₂) := by
  rw [dft2D_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, dft_apply, Finset.smul_sum, mul_smul]

private lemma aux_dft3D_eq_dft_dft2D (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E)
    (k₁ : ZMod N₁) (k₂ : ZMod N₂) (k₃ : ZMod N₃) :
    (∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, (stdAddChar (-(p.1 * k₁)) *
        stdAddChar (-(p.2.1 * k₂)) * stdAddChar (-(p.2.2 * k₃))) • X p) =
      𝓕 (fun n₃ ↦ dft2D (fun p : ZMod N₁ × ZMod N₂ ↦ X (p.1, p.2, n₃)) (k₁, k₂)) k₃ := by
  rw [dft_apply]; simp_rw [dft2D_apply, Finset.smul_sum]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun n₃ _ ↦ by
    rw [mul_comm _ (stdAddChar (-(n₃ * k₃))), mul_smul]

private lemma aux_invDFT3D_eq_dft2D_symm_dft_symm (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ → E)
    (n₁ : ZMod N₁) (n₂ : ZMod N₂) (n₃ : ZMod N₃) :
    (((N₁ * N₂ * N₃ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃,
        (stdAddChar (n₁ * q.1) * stdAddChar (n₂ * q.2.1) * stdAddChar (n₃ * q.2.2)) • Y q) =
      dft2D.symm (fun q : ZMod N₁ × ZMod N₂ ↦ 𝓕⁻ (fun k₃ ↦ Y (q.1, q.2, k₃)) n₃) (n₁, n₂) := by
  rw [dft2D_symm_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, invDFT_apply, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun k₃ _ ↦ ?_
  rw [mul_comm k₃ n₃]; congr 1; push_cast; ring

private lemma aux_invDFT3D_eq_dft_symm_dft2D_symm (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ → E)
    (n₁ : ZMod N₁) (n₂ : ZMod N₂) (n₃ : ZMod N₃) :
    (((N₁ * N₂ * N₃ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃,
        (stdAddChar (n₁ * q.1) * stdAddChar (n₂ * q.2.1) * stdAddChar (n₃ * q.2.2)) • Y q) =
      𝓕⁻ (fun k₃ ↦ dft2D.symm (fun q : ZMod N₁ × ZMod N₂ ↦ Y (q.1, q.2, k₃)) (n₁, n₂)) n₃ := by
  rw [invDFT_apply]; simp_rw [dft2D_symm_apply, Finset.smul_sum, smul_smul]
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun k₃ _ ↦ ?_
  rw [mul_comm k₃ n₃]; congr 1; push_cast; ring

/-- The 3D DFT on `ZMod N₁ × ZMod N₂ × ZMod N₃`, bundled as a $\mathbb{C}$-linear equivalence. -/
noncomputable def dft3D :
    (ZMod N₁ × ZMod N₂ × ZMod N₃ → E) ≃ₗ[ℂ] (ZMod N₁ × ZMod N₂ × ZMod N₃ → E) where
  toFun X q := ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, (stdAddChar (-(p.1 * q.1)) *
    stdAddChar (-(p.2.1 * q.2.1)) * stdAddChar (-(p.2.2 * q.2.2))) • X p
  invFun Y p := ((N₁ * N₂ * N₃ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃,
    (stdAddChar (p.1 * q.1) * stdAddChar (p.2.1 * q.2.1) * stdAddChar (p.2.2 * q.2.2)) • Y q
  map_add' _ _ := by ext q; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by
    ext q; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c]
  left_inv X := by
    ext ⟨n₁, n₂, n₃⟩; dsimp only; rw [aux_invDFT3D_eq_dft2D_symm_dft_symm]
    have hinner : (fun q : ZMod N₁ × ZMod N₂ ↦ 𝓕⁻ (fun k₃ ↦ ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃,
        (stdAddChar (-(p.1 * q.1)) * stdAddChar (-(p.2.1 * q.2)) *
          stdAddChar (-(p.2.2 * k₃))) • X p) n₃) =
        dft2D (fun p : ZMod N₁ × ZMod N₂ ↦ X (p.1, p.2, n₃)) := by
      ext q; simp_rw [aux_dft3D_eq_dft_dft2D X q.1 q.2]; exact congrFun (dft.symm_apply_apply _) n₃
    rw [hinner]; exact congrFun (dft2D.symm_apply_apply _) (n₁, n₂)
  right_inv Y := by
    ext ⟨k₁, k₂, k₃⟩; dsimp only; rw [aux_dft3D_eq_dft2D_dft]
    have hinner : (fun p : ZMod N₁ × ZMod N₂ ↦ 𝓕 (fun n₃ ↦ ((N₁ * N₂ * N₃ : ℕ) : ℂ)⁻¹ •
        ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃, (stdAddChar (p.1 * q.1) *
          stdAddChar (p.2 * q.2.1) * stdAddChar (n₃ * q.2.2)) • Y q) k₃) =
        dft2D.symm (fun q : ZMod N₁ × ZMod N₂ ↦ Y (q.1, q.2, k₃)) := by
      ext p; simp_rw [aux_invDFT3D_eq_dft_symm_dft2D_symm Y p.1 p.2]
      exact congrFun (dft.apply_symm_apply _) k₃
    rw [hinner]; exact congrFun (dft2D.apply_symm_apply _) (k₁, k₂)

/-- Function-level definitional formula for `ZMod.dft3D`. -/
theorem dft3D_def (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    dft3D X = fun q ↦ ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, (stdAddChar (-(p.1 * q.1)) *
      stdAddChar (-(p.2.1 * q.2.1)) * stdAddChar (-(p.2.2 * q.2.2))) • X p := by rfl

/-- Pointwise evaluation formula for `ZMod.dft3D`. -/
@[simp, grind =]
theorem dft3D_apply (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) (q : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    dft3D X q = ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, (stdAddChar (-(p.1 * q.1)) *
      stdAddChar (-(p.2.1 * q.2.1)) * stdAddChar (-(p.2.2 * q.2.2))) • X p := by rfl

/-- Function-level definitional formula for `ZMod.dft3D.symm`. -/
theorem dft3D_symm_def (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    dft3D.symm Y = fun p ↦ ((N₁ * N₂ * N₃ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃,
      (stdAddChar (p.1 * q.1) * stdAddChar (p.2.1 * q.2.1) *
        stdAddChar (p.2.2 * q.2.2)) • Y q := by rfl

/-- Pointwise evaluation formula for `ZMod.dft3D.symm`. -/
@[simp, grind =]
theorem dft3D_symm_apply (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) (p : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    dft3D.symm Y p = ((N₁ * N₂ * N₃ : ℕ) : ℂ)⁻¹ • ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃,
      (stdAddChar (p.1 * q.1) * stdAddChar (p.2.1 * q.2.1) *
        stdAddChar (p.2.2 * q.2.2)) • Y q := by rfl

/-- Separable factorization of `ZMod.dft3D` into `ZMod.dft2D` and `ZMod.dft`. -/
theorem dft3D_eq_dft2D_dft (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E)
    (k₁ : ZMod N₁) (k₂ : ZMod N₂) (k₃ : ZMod N₃) : dft3D X (k₁, k₂, k₃) =
      dft2D (fun p : ZMod N₁ × ZMod N₂ ↦ 𝓕 (fun n₃ ↦ X (p.1, p.2, n₃)) k₃) (k₁, k₂) :=
  aux_dft3D_eq_dft2D_dft X k₁ k₂ k₃

/-- The 3D DFT of the zero array vanishes identically. -/
theorem dft3D_zero : dft3D (0 : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) = 0 := dft3D.map_zero

/-- Evaluation of `ZMod.dft3D` at the zero frequency sums all array entries. -/
theorem dft3D_apply_zero (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    dft3D X 0 = ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, X p := by simp [dft3D_apply]

end VectorSpace

/-- Conjugate symmetry of `ZMod.dft3D` for real-valued 3D arrays. -/
theorem dft3D_real_neg (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → ℝ) (q : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    dft3D (fun p ↦ (X p : ℂ)) (-q) = star (dft3D (fun p ↦ (X p : ℂ)) q) := by
  rw [dft3D_apply, dft3D_apply, star_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, star_mul', star_mul', star_mul', star_stdAddChar_aux,
    star_stdAddChar_aux, star_stdAddChar_aux, Complex.star_def, Complex.conj_ofReal]
  simp [mul_neg, neg_neg]

/-- Conjugate symmetry of `ZMod.dft3D` for integer-valued 3D arrays. -/
theorem dft3D_intCast_neg (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → ℤ) (q : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    dft3D (fun p ↦ (X p : ℂ)) (-q) = star (dft3D (fun p ↦ (X p : ℂ)) q) := by
  simpa only [Complex.ofReal_intCast] using dft3D_real_neg (fun p ↦ (X p : ℝ)) q

/-- Exact 3D Parseval–Plancherel identity for `ZMod.dft3D` on any complex inner product space. -/
theorem sum_norm_dft3D_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖dft3D X q‖ ^ 2 =
      (N₁ * N₂ * N₃ : ℝ) * ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖X p‖ ^ 2 := by
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_lhs => simp only [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := ZMod N₂))]
  conv_lhs => rw [Finset.sum_comm]
  have hk₃ (k₃ : ZMod N₃) : (∑ k₁ : ZMod N₁, ∑ k₂ : ZMod N₂, ‖dft3D X (k₁, k₂, k₃)‖ ^ 2) =
      (N₁ * N₂ : ℝ) * ∑ p : ZMod N₁ × ZMod N₂, ‖𝓕 (fun n₃ ↦ X (p.1, p.2, n₃)) k₃‖ ^ 2 := by
    rw [← Fintype.sum_prod_type' (fun k₁ k₂ ↦ ‖dft3D X (k₁, k₂, k₃)‖ ^ 2)]
    simp_rw [show ∀ q : ZMod N₁ × ZMod N₂, dft3D X (q.1, q.2, k₃) =
        dft2D (fun p : ZMod N₁ × ZMod N₂ ↦ 𝓕 (fun n₃ ↦ X (p.1, p.2, n₃)) k₃) q from
      fun q ↦ dft3D_eq_dft2D_dft X q.1 q.2 k₃]
    exact sum_norm_dft2D_sq_eq _
  simp_rw [hk₃, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [show ∀ p : ZMod N₁ × ZMod N₂, ∑ k₃ : ZMod N₃, ‖𝓕 (fun n₃ ↦ X (p.1, p.2, n₃)) k₃‖ ^ 2 =
      (N₃ : ℝ) * ∑ n₃ : ZMod N₃, ‖X (p.1, p.2, n₃)‖ ^ 2 from
    fun p ↦ sum_norm_dft_sq_eq _, ← Finset.mul_sum, ← mul_assoc]; congr 1
  refine (Fintype.sum_prod_type (f := fun q : (ZMod N₁ × ZMod N₂) × ZMod N₃ ↦
    ‖X (q.1.1, q.1.2, q.2)‖ ^ 2)).symm.trans ?_
  exact Fintype.sum_equiv (Equiv.prodAssoc (ZMod N₁) (ZMod N₂) (ZMod N₃))
    (fun q : (ZMod N₁ × ZMod N₂) × ZMod N₃ ↦ ‖X (q.1.1, q.1.2, q.2)‖ ^ 2)
    (fun p : ZMod N₁ × ZMod N₂ × ZMod N₃ ↦ ‖X p‖ ^ 2) fun _ ↦ rfl

end DFT3D

/-! ### Unitary 3D DFT, Parseval Energy Preservation, and Top-$K$ Optimal Truncation -/

section UnitaryDFT3D
variable {N₁ N₂ N₃ : ℕ} [NeZero N₁] [NeZero N₂] [NeZero N₃]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma sqrt_mul_three_ne_zero : (Real.sqrt (N₁ * N₂ * N₃ : ℝ) : ℂ) ≠ 0 := by
  have hpos : (0 : ℝ) < N₁ * N₂ * N₃ := by positivity [NeZero.pos N₁, NeZero.pos N₂, NeZero.pos N₃]
  exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'

/-- The unitary 3D DFT on `E`, given by $(N_1 N_2 N_3)^{-1/2} \mathcal{F}_{\mathrm{3D}}$. -/
noncomputable def unitaryDFT3D :
    (ZMod N₁ × ZMod N₂ × ZMod N₃ → E) →ₗ[ℂ] (ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :=
  (Real.sqrt (N₁ * N₂ * N₃ : ℝ) : ℂ)⁻¹ • dft3D.toLinearMap

/-- Function-level definitional formula for `ZMod.unitaryDFT3D`. -/
theorem unitaryDFT3D_def (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    unitaryDFT3D X = (Real.sqrt (N₁ * N₂ * N₃ : ℝ) : ℂ)⁻¹ • dft3D X := by rfl

/-- Pointwise evaluation formula for `ZMod.unitaryDFT3D`. -/
@[simp, grind =]
theorem unitaryDFT3D_apply (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) (q : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    unitaryDFT3D X q = (Real.sqrt (N₁ * N₂ * N₃ : ℝ) : ℂ)⁻¹ • dft3D X q := by rfl

/-- The unitary inverse 3D DFT on `E`, given by
$(N_1 N_2 N_3)^{1/2} \mathcal{F}_{\mathrm{3D}}^{-1}$. -/
noncomputable def unitaryIDFT3D :
    (ZMod N₁ × ZMod N₂ × ZMod N₃ → E) →ₗ[ℂ] (ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :=
  (Real.sqrt (N₁ * N₂ * N₃ : ℝ) : ℂ) • dft3D.symm.toLinearMap

/-- Function-level definitional formula for `ZMod.unitaryIDFT3D`. -/
theorem unitaryIDFT3D_def (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    unitaryIDFT3D Y = (Real.sqrt (N₁ * N₂ * N₃ : ℝ) : ℂ) • dft3D.symm Y := by rfl

/-- Pointwise evaluation formula for `ZMod.unitaryIDFT3D`. -/
@[simp, grind =]
theorem unitaryIDFT3D_apply (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ →
    E) (p : ZMod N₁ × ZMod N₂ × ZMod N₃) :
    unitaryIDFT3D Y p = (Real.sqrt (N₁ * N₂ * N₃ : ℝ) : ℂ) • dft3D.symm Y p := by rfl

/-- `ZMod.unitaryIDFT3D` is a left inverse of `ZMod.unitaryDFT3D`. -/
@[simp]
theorem unitaryIDFT3D_unitaryDFT3D (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    unitaryIDFT3D (unitaryDFT3D X) = X := by
  rw [unitaryIDFT3D_def, unitaryDFT3D_def, dft3D.symm.map_smul, smul_smul,
    mul_inv_cancel₀ sqrt_mul_three_ne_zero, one_smul, dft3D.symm_apply_apply]

/-- `ZMod.unitaryIDFT3D` is a right inverse of `ZMod.unitaryDFT3D`. -/
@[simp]
theorem unitaryDFT3D_unitaryIDFT3D (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    unitaryDFT3D (unitaryIDFT3D Y) = Y := by
  rw [unitaryDFT3D_def, unitaryIDFT3D_def, dft3D.map_smul, smul_smul,
    inv_mul_cancel₀ sqrt_mul_three_ne_zero, one_smul, dft3D.apply_symm_apply]

/-- Exact Parseval $\ell^2$ energy preservation for `ZMod.unitaryDFT3D`. -/
theorem sum_norm_unitaryDFT3D_sq_eq (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖unitaryDFT3D X q‖ ^ 2 =
      ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖X p‖ ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ N₁ * N₂ * N₃ := by positivity
  have hne : (N₁ * N₂ * N₃ : ℝ) ≠ 0 := by positivity [NeZero.pos N₁, NeZero.pos N₂, NeZero.pos N₃]
  simp_rw [show ∀ q, ‖unitaryDFT3D X q‖ ^ 2 = (N₁ * N₂ * N₃ : ℝ)⁻¹ * ‖dft3D X q‖ ^ 2 from fun q ↦ by
    rw [unitaryDFT3D_apply, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hnonneg],
    ← Finset.mul_sum, sum_norm_dft3D_sq_eq, inv_mul_cancel_left₀ hne]

/-- Exact Parseval $\ell^2$ energy preservation for `ZMod.unitaryIDFT3D`. -/
theorem sum_norm_unitaryIDFT3D_sq_eq (Y : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) :
    ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖unitaryIDFT3D Y p‖ ^ 2 =
      ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃, ‖Y q‖ ^ 2 := by
  have h := sum_norm_unitaryDFT3D_sq_eq (unitaryIDFT3D Y)
  rw [unitaryDFT3D_unitaryIDFT3D] at h; exact h.symm

private lemma sum_norm_sq_sub_mask_idft3D (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E)
    (T : Finset (ZMod N₁ × ZMod N₂ × ZMod N₃)) :
    ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃,
        ‖X p - unitaryIDFT3D (fun q ↦ if q ∈ T then unitaryDFT3D X q else 0) p‖ ^ 2 =
      ∑ q : ZMod N₁ × ZMod N₂ × ZMod N₃,
        ‖unitaryDFT3D X q - (if q ∈ T then unitaryDFT3D X q else 0)‖ ^ 2 := by
  have hfun : X - unitaryIDFT3D (fun q ↦ if q ∈ T then unitaryDFT3D X q else 0) =
      unitaryIDFT3D (fun q ↦ unitaryDFT3D X q - (if q ∈ T then unitaryDFT3D X q else 0)) := by
    have h := congrArg unitaryIDFT3D (show unitaryDFT3D X -
        (fun q ↦ if q ∈ T then unitaryDFT3D X q else 0) =
        fun q ↦ unitaryDFT3D X q - (if q ∈ T then unitaryDFT3D X q else 0) from rfl)
    rwa [map_sub, unitaryIDFT3D_unitaryDFT3D] at h
  simp_rw [show ∀ p, X p - unitaryIDFT3D (fun q ↦ if q ∈ T then unitaryDFT3D X q else 0) p =
      unitaryIDFT3D (fun q ↦ unitaryDFT3D X q - (if q ∈ T then unitaryDFT3D X q else 0)) p from
    fun p ↦ congrFun hfun p]
  exact sum_norm_unitaryIDFT3D_sq_eq _

/-- Spectral $K$-term hard-thresholding optimality for `ZMod.unitaryDFT3D`: keeping the top-$K$
Fourier modes minimizes spatial $\ell^2$ error among all masks of cardinality at most `K`. -/
theorem unitaryDFT3D_topK_optimal (X : ZMod N₁ × ZMod N₂ × ZMod N₃ → E) (K : ℕ)
    {S : Finset (ZMod N₁ × ZMod N₂ × ZMod N₃)} (hS : S.card ≤ K) :
    ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃,
        ‖X p - unitaryIDFT3D (fun q ↦
          if q ∈ Finset.topKSupport K (unitaryDFT3D X) then unitaryDFT3D X q else 0) p‖ ^ 2 ≤
      ∑ p : ZMod N₁ × ZMod N₂ × ZMod N₃,
        ‖X p - unitaryIDFT3D (fun q ↦ if q ∈ S then unitaryDFT3D X q else 0) p‖ ^ 2 := by
  rw [sum_norm_sq_sub_mask_idft3D, sum_norm_sq_sub_mask_idft3D]
  exact Finset.sum_norm_sq_topKSupport_le (unitaryDFT3D X) hS

end UnitaryDFT3D

section Witness

/-- Concrete non-trivial witness on `ZMod 2 × ZMod 2 × ZMod 2`: a signal of spatial energy `21`
exhibiting exact Parseval energy preservation, `topKSupport 2` identification
`{(0, 0, 0), (0, 0, 1)}`, and a strict $\ell^2$ gap over a suboptimal 2-element mask. -/
theorem exists_nontrivial_unitaryDFT3D_topK_fin2 :
    ∃ (X : ZMod 2 × ZMod 2 × ZMod 2 → ℂ) (S : Finset (ZMod 2 × ZMod 2 × ZMod 2)),
      X ≠ 0 ∧ S.card = 2 ∧ (Finset.topKSupport 2 (unitaryDFT3D X)).card = 2 ∧
      ∑ q, ‖unitaryDFT3D X q‖ ^ 2 = ∑ p, ‖X p‖ ^ 2 ∧ 0 < ∑ p, ‖X p‖ ^ 2 ∧
      ∑ p, ‖X p - unitaryIDFT3D (fun q ↦
        if q ∈ Finset.topKSupport 2 (unitaryDFT3D X) then unitaryDFT3D X q else 0) p‖ ^ 2 <
      ∑ p, ‖X p - unitaryIDFT3D (fun q ↦ if q ∈ S then unitaryDFT3D X q else 0) p‖ ^ 2 := by
  let X : ZMod 2 × ZMod 2 × ZMod 2 → ℂ := fun p ↦
    if p = (0, 0, 0) then 4 else if p = (1, 0, 0) then 2 else if p = (0, 1, 0) then 1 else 0
  let T : Finset (ZMod 2 × ZMod 2 × ZMod 2) := {(0, 0, 0), (0, 0, 1)}
  let S : Finset (ZMod 2 × ZMod 2 × ZMod 2) := {(0, 0, 0), (0, 1, 0)}
  have hhalf : stdAddChar (1 : ZMod 2) = -1 := stdAddChar_half_period (h := 1) (L := 2) rfl
  have hz2 (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide
  have hdft_eval (q : ZMod 2 × ZMod 2 × ZMod 2) :
      dft3D X q = 4 + 2 * stdAddChar q.1 + stdAddChar q.2.1 := by
    rcases q with ⟨q₁, q₂, q₃⟩; rw [dft3D_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsum2 (f : ZMod 2 → ℂ) : ∑ x : ZMod 2, f x = f 0 + f 1 := by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    have hne01 : (0 : ZMod 2) ≠ 1 := by decide
    have hneg (z : ZMod 2) : -z = z := by revert z; decide
    simp only [X, hsum2, smul_eq_mul, Prod.mk.injEq, hne01, hne01.symm, and_false, and_true,
      ite_false, ite_true, mul_zero, add_zero, mul_one, zero_mul, AddChar.map_zero_eq_one, one_mul,
      hneg]
    ring
  have hdft_val (q : ZMod 2 × ZMod 2 × ZMod 2) :
      ‖dft3D X q‖ = if q.1 = 0 ∧ q.2.1 = 0 then 7 else
        if q.1 = 0 ∧ q.2.1 = 1 then 5 else if q.1 = 1 ∧ q.2.1 = 0 then 3 else 1 := by
    rw [hdft_eval]; rcases q with ⟨q₁, q₂, q₃⟩
    rcases hz2 q₁ with rfl | rfl <;> rcases hz2 q₂ with rfl | rfl <;>
      simp [AddChar.map_zero_eq_one, hhalf] <;> norm_num
  have hnorm_u (q : ZMod 2 × ZMod 2 × ZMod 2) :
      ‖unitaryDFT3D X q‖ = (Real.sqrt 8)⁻¹ * ‖dft3D X q‖ := by
    rw [unitaryDFT3D_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]; norm_num
  have htop : Finset.topKSupport 2 (unitaryDFT3D X) = T := by
    refine Finset.topKSupport_eq_of_strict (by decide) fun x hx y hy ↦ ?_
    rw [hnorm_u, hnorm_u]; refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hx' : x.1 = 0 ∧ x.2.1 = 0 := by
      simp only [T, Finset.mem_insert,
        Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> simp
    have hy' : ¬ (y.1 = 0 ∧ y.2.1 = 0) := fun hy0 ↦ hy <| by
      rcases y with ⟨y₁, y₂, y₃⟩; dsimp only at hy0; rcases hy0 with ⟨rfl, rfl⟩
      rcases hz2 y₃ with rfl | rfl <;> decide
    rw [hdft_val x, hdft_val y]; simp only [hx'.1, hx'.2, and_self, ite_true]
    split_ifs <;> norm_num at *
  have hT_gt_S : ∑ q ∈ S, ‖unitaryDFT3D X q‖ ^ 2 < ∑ q ∈ T, ‖unitaryDFT3D X q‖ ^ 2 := by
    rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    simp only [hnorm_u, hdft_val]; norm_num
    have hinv_pos : 0 < (Real.sqrt 8)⁻¹ ^ 2 := by positivity
    nlinarith
  refine ⟨X, S, fun h0 ↦ by have h := congrFun h0 (0, 0, 0); simp [X] at h, by decide,
    by rw [htop]; decide, sum_norm_unitaryDFT3D_sq_eq X,
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨(0, 0, 0), Finset.mem_univ _, by simp [X]⟩, ?_⟩
  rw [sum_norm_sq_sub_mask_idft3D, sum_norm_sq_sub_mask_idft3D,
    Finset.sum_norm_sq_sub_mask_eq, Finset.sum_norm_sq_sub_mask_eq, htop]
  exact sub_lt_sub_left hT_gt_S _

end Witness

end ZMod
