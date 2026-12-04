module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sylvester Positive Inertia Index for Finite-Dimensional Real Bilinear Forms

This file establishes the basis-free Sylvester positive inertia index `posIndex` on
finite-dimensional real vector spaces via the real spectral theorem, including orthogonal
additivity, isotropic complement signature computation, and constancy along affine pencils.
-/

namespace SoergelHodge

@[expose] public section

/-! ### Section 2: Sylvester Positive Inertia Index via the Real Spectral Theorem -/

/-- Basis-free Sylvester positive inertia index of a bilinear form `B` on `E`: the largest
dimension of a subspace on which `B` is strictly positive definite. -/
noncomputable def posIndex {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧ ∀ x ∈ W, x ≠ 0 → 0 < B x x}

/-- Restriction of a bilinear form `B` to a submodule `W ≤ E`. -/
def restrictForm {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (W : Submodule ℝ E) : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  B.compl₁₂ W.subtype W.subtype

@[simp] theorem restrictForm_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (W : Submodule ℝ E) (x y : W) :
    restrictForm B W x y = B x.1 y.1 := rfl

lemma posIndex_bddAbove {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    BddAbove {k : ℕ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧ ∀ x ∈ W, x ≠ 0 → 0 < B x x} :=
  ⟨Module.finrank ℝ E, by rintro k ⟨W, rfl, _⟩; exact Submodule.finrank_le W⟩

lemma posIndex_nonempty {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    ({k : ℕ | ∃ W : Submodule ℝ E, Module.finrank ℝ W = k ∧
      ∀ x ∈ W, x ≠ 0 → 0 < B x x}).Nonempty :=
  ⟨0, ⊥, finrank_bot ℝ E, fun _ hx hne ↦ absurd hx hne⟩

lemma finrank_le_posIndex_of_posDef {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (W : Submodule ℝ E) (hpos : ∀ x ∈ W, x ≠ 0 → 0 < B x x) :
    Module.finrank ℝ W ≤ posIndex B :=
  le_csSup (posIndex_bddAbove B) ⟨W, rfl, hpos⟩

lemma posIndex_le_finrank {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : posIndex B ≤ Module.finrank ℝ E :=
  csSup_le (posIndex_nonempty B) (by rintro k ⟨W, rfl, _⟩; exact Submodule.finrank_le W)

lemma posIndex_add_finrank_le_of_negSemiDef {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (N : Submodule ℝ E)
    (hneg : ∀ x ∈ N, B x x ≤ 0) :
    posIndex B + Module.finrank ℝ N ≤ Module.finrank ℝ E := by
  have hle : posIndex B ≤ Module.finrank ℝ E - Module.finrank ℝ N := by
    refine csSup_le (posIndex_nonempty B) ?_
    rintro k ⟨W, rfl, hpos⟩
    have hdisj : W ⊓ N = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x ⟨hxW, hxN⟩
      by_contra hne
      linarith [hpos x hxW hne, hneg x hxN]
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W N
    rw [hdisj, finrank_bot, add_zero] at hsum
    have hleE : Module.finrank ℝ (W ⊔ N : Submodule ℝ E) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    omega
  have hN : Module.finrank ℝ N ≤ Module.finrank ℝ E := Submodule.finrank_le N
  omega

lemma posIndex_congr {E E' : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    [AddCommGroup E'] [Module ℝ E'] [Module.Finite ℝ E']
    (e : E ≃ₗ[ℝ] E') (B : E' →ₗ[ℝ] E' →ₗ[ℝ] ℝ) :
    posIndex (B.compl₁₂ e.toLinearMap e.toLinearMap) = posIndex B := by
  apply le_antisymm
  · refine csSup_le (posIndex_nonempty _) ?_
    rintro k ⟨W, rfl, hpos⟩
    refine le_csSup (posIndex_bddAbove B) ⟨W.map e.toLinearMap, ?_, ?_⟩
    · exact LinearEquiv.finrank_map_eq e W
    · rintro y ⟨x, hxW, rfl⟩ hne
      exact hpos x hxW (fun h0 ↦ hne (by simp [h0]))
  · refine csSup_le (posIndex_nonempty _) ?_
    rintro k ⟨W, rfl, hpos⟩
    refine le_csSup (posIndex_bddAbove _) ⟨W.map e.symm.toLinearMap, ?_, ?_⟩
    · exact LinearEquiv.finrank_map_eq e.symm W
    · rintro x ⟨y, hyW, rfl⟩ hne
      have hy0 : y ≠ 0 := fun h0 ↦ hne (by simp [h0])
      simpa using hpos y hyW hy0

/-- The symmetric linear operator on `EuclideanSpace ℝ (Fin n)` representing a symmetric bilinear
form via the standard basis `b = Module.finBasis ℝ E`. -/
private noncomputable def euclideanOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  let b := Module.finBasis ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
  { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ B (e.symm x) (b i))
    map_add' := fun x y ↦ by ext i; simp [map_add]
    map_smul' := fun r x ↦ by ext i; simp [map_smul] }

private lemma inner_euclideanOp {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (x y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    inner ℝ (euclideanOp B x) y =
      B ((Module.finBasis ℝ E).equivFun.symm (WithLp.ofLp x))
        ((Module.finBasis ℝ E).equivFun.symm (WithLp.ofLp y)) := by
  let b := Module.finBasis ℝ E
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, euclideanOp, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp]
  have hy : b.equivFun.symm (WithLp.ofLp y) = ∑ i, WithLp.ofLp y i • b i := by
    rw [Module.Basis.equivFun_symm_apply]
  conv_rhs => rw [hy, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  simp only [b, LinearEquiv.trans_symm, LinearEquiv.symm_symm, LinearEquiv.trans_apply,
    WithLp.linearEquiv_apply]
  rfl

private lemma euclideanOp_isSymmetric {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (hsym : ∀ x y, B x y = B y x) :
    (euclideanOp B).IsSymmetric := by
  intro x y
  rw [inner_euclideanOp, real_inner_comm, inner_euclideanOp, hsym]

/-- Spectral splitting of a nondegenerate symmetric bilinear form `B` on a finite-dimensional real
vector space into positive- and negative-definite subspaces with explicit Euclidean norm bounds. -/
theorem exists_spectral_split {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) :
    let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
      (Module.finBasis ℝ E).equivFun.trans
        (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
    ∃ (Ep Em : Submodule ℝ E) (ε : ℝ),
      0 < ε ∧
      Module.finrank ℝ Ep + Module.finrank ℝ Em = Module.finrank ℝ E ∧
      (∀ x ∈ Ep, ε * ‖e x‖ ^ 2 ≤ B x x) ∧
      (∀ x ∈ Em, B x x ≤ -(ε * ‖e x‖ ^ 2)) := by
  classical
  let b := Module.finBasis ℝ E
  let n := Module.finrank ℝ E
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    b.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hT : (euclideanOp B).IsSymmetric := euclideanOp_isSymmetric hsym
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let u := hT.eigenvectorBasis hdim
  let lam := hT.eigenvalues hdim
  have hlam_ne : ∀ i : Fin n, lam i ≠ 0 := by
    intro i hi
    have hTu : euclideanOp B (u i) = 0 := by
      have h1 := hT.apply_eigenvectorBasis hdim i
      change euclideanOp B (u i) = (lam i) • u i at h1
      rw [h1, hi, zero_smul]
    have h0 : e.symm (u i) = 0 := by
      apply hnd
      intro y
      have h1 := inner_euclideanOp B (u i) (e y)
      rw [hTu, inner_zero_left] at h1
      have hey : b.equivFun.symm (WithLp.ofLp (e y)) = y := by
        change e.symm (e y) = y; exact e.symm_apply_apply y
      have heu : b.equivFun.symm (WithLp.ofLp (u i)) = e.symm (u i) := rfl
      rw [hey, heu] at h1
      exact h1.symm
    have hui0 : u i = 0 := by simpa using congrArg e h0
    exact u.toBasis.ne_zero i hui0
  let sPos : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < lam i
  let sNeg : Finset (Fin n) := Finset.univ.filter fun i ↦ lam i < 0
  let Fp : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (u '' (sPos : Set (Fin n)))
  let Fm : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    Submodule.span ℝ (u '' (sNeg : Set (Fin n)))
  let Ep : Submodule ℝ E := Fp.map e.symm.toLinearMap
  let Em : Submodule ℝ E := Fm.map e.symm.toLinearMap
  have hfin_Fp : Module.finrank ℝ Fp = sPos.card := by
    have hli : LinearIndependent ℝ (fun i : sPos ↦ u i.1) :=
      u.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hsp : Fp = Submodule.span ℝ (Set.range (fun i : sPos ↦ u i.1)) := by
      dsimp only [Fp]; congr 1; ext x; simp
    rw [hsp, finrank_span_eq_card hli, Fintype.card_coe]
  have hfin_Fm : Module.finrank ℝ Fm = sNeg.card := by
    have hli : LinearIndependent ℝ (fun i : sNeg ↦ u i.1) :=
      u.toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
    have hsp : Fm = Submodule.span ℝ (Set.range (fun i : sNeg ↦ u i.1)) := by
      dsimp only [Fm]; congr 1; ext x; simp
    rw [hsp, finrank_span_eq_card hli, Fintype.card_coe]
  have hcard : sPos.card + sNeg.card = n := by
    have hdisj : Disjoint sPos sNeg := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
    have hunion : sPos ∪ sNeg = Finset.univ := by
      ext i; simp only [sPos, sNeg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      exact lt_or_gt_of_ne (hlam_ne i).symm
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin n, ε ≤ |lam i| := by
    by_cases hn : n = 0
    · refine ⟨1, zero_lt_one, fun i ↦ absurd i.isLt (by omega)⟩
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      let ε := Finset.univ.inf' hne fun i ↦ |lam i|
      refine ⟨ε, ?_, fun i ↦ Finset.inf'_le (fun j ↦ |lam j|) (Finset.mem_univ i)⟩
      rw [Finset.lt_inf'_iff]
      intro i _
      exact abs_pos.mpr (hlam_ne i)
  obtain ⟨ε, hεpos, hεle⟩ := hε_ex
  have hquad : ∀ v : EuclideanSpace ℝ (Fin n),
      B (e.symm v) (e.symm v) = ∑ i : Fin n, lam i * (u.repr v i) ^ 2 := by
    intro v
    have h1 : B (e.symm v) (e.symm v) = inner ℝ (euclideanOp B v) v :=
      (inner_euclideanOp B v v).symm
    rw [h1, ← u.repr.inner_map_map (euclideanOp B v) v, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev := hT.eigenvectorBasis_apply_self_apply hdim v i
    change (u.repr (euclideanOp B v)).ofLp i = lam i * (u.repr v).ofLp i at hev
    rw [hev]
    ring
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ 2 = ∑ i : Fin n, (u.repr v i) ^ 2 := by
    intro v
    rw [← real_inner_self_eq_norm_sq, ← u.repr.inner_map_map v v,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hrepr_zero_of_span : ∀ (S : Finset (Fin n)) (v : EuclideanSpace ℝ (Fin n)),
      v ∈ Submodule.span ℝ (u '' (S : Set (Fin n))) → ∀ i : Fin n, i ∉ S → u.repr v i = 0 := by
    intro S v hv i hi
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun r a _ ha ↦ by simp [ha]) hv
    rintro _ ⟨j, hj, rfl⟩
    have hne : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [OrthonormalBasis.repr_apply_apply, orthonormal_iff_ite.mp u.orthonormal i j,
      ite_eq_right hne]
  refine ⟨Ep, Em, ε, hεpos, ?_, ?_, ?_⟩
  · rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hfin_Fp, hfin_Fm, hcard]
  · rintro x ⟨v, hvFp, rfl⟩
    have hv : e (e.symm v) = v := e.apply_symm_apply v
    change ε * ‖e (e.symm v)‖ ^ 2 ≤ B (e.symm v) (e.symm v)
    rw [hv, hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ sPos
    · have hpos : 0 < lam i := (Finset.mem_filter.mp hi).2
      have hεi : ε ≤ lam i := by simpa [abs_of_pos hpos] using hεle i
      exact mul_le_mul_of_nonneg_right hεi (sq_nonneg _)
    · rw [hrepr_zero_of_span sPos v hvFp i hi]; simp
  · rintro x ⟨v, hvFm, rfl⟩
    have hv : e (e.symm v) = v := e.apply_symm_apply v
    change B (e.symm v) (e.symm v) ≤ -(ε * ‖e (e.symm v)‖ ^ 2)
    rw [hv, hnorm, hquad, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ sNeg
    · have hneg : lam i < 0 := (Finset.mem_filter.mp hi).2
      have hεi : lam i ≤ -ε := by
        have := hεle i; rw [abs_of_neg hneg] at this; linarith
      calc lam i * (u.repr v i) ^ 2
          ≤ (-ε) * (u.repr v i) ^ 2 := mul_le_mul_of_nonneg_right hεi (sq_nonneg _)
        _ = -(ε * (u.repr v i) ^ 2) := by ring
    · rw [hrepr_zero_of_span sNeg v hvFm i hi]; simp

/-- For a nondegenerate symmetric bilinear form `B`, `posIndex B + posIndex (-B) = finrank E`. -/
theorem posIndex_add_neg {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) :
    posIndex B + posIndex (-B) = Module.finrank ℝ E := by
  obtain ⟨Ep, Em, ε, hε, hdim, hEp, hEm⟩ := exists_spectral_split B hsym hnd
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
  have hEp_pos : ∀ x ∈ Ep, x ≠ 0 → 0 < B x x := fun x hx hne ↦ by
    have hnorm : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hne))
    linarith [hEp x hx, mul_pos hε hnorm]
  have hEm_neg : ∀ x ∈ Em, x ≠ 0 → B x x < 0 := fun x hx hne ↦ by
    have hnorm : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hne))
    linarith [hEm x hx, mul_pos hε hnorm]
  have h1 : Module.finrank ℝ Ep ≤ posIndex B := finrank_le_posIndex_of_posDef B Ep hEp_pos
  have h2 : Module.finrank ℝ Em ≤ posIndex (-B) :=
    finrank_le_posIndex_of_posDef (-B) Em fun x hx hne ↦ by
      simp only [LinearMap.neg_apply, neg_pos]; exact hEm_neg x hx hne
  have h3 : posIndex B + Module.finrank ℝ Em ≤ Module.finrank ℝ E :=
    posIndex_add_finrank_le_of_negSemiDef B Em fun x hx ↦ by
      by_cases h0 : x = 0
      · subst h0; simp
      · exact le_of_lt (hEm_neg x hx h0)
  have h4 : posIndex (-B) + Module.finrank ℝ Ep ≤ Module.finrank ℝ E :=
    posIndex_add_finrank_le_of_negSemiDef (-B) Ep fun x hx ↦ by
      simp only [LinearMap.neg_apply, neg_nonpos]
      by_cases h0 : x = 0
      · subst h0; simp
      · exact le_of_lt (hEp_pos x hx h0)
  omega

/-- A nondegenerate symmetric bilinear form with `posIndex B = finrank E` is positive definite. -/
theorem posDef_of_posIndex_eq_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hpi : posIndex B = Module.finrank ℝ E) :
    ∀ x : E, x ≠ 0 → 0 < B x x := by
  obtain ⟨Ep, Em, ε, hε, hdim, hEp, hEm⟩ := exists_spectral_split B hsym hnd
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
  have hEm_neg : ∀ x ∈ Em, B x x ≤ 0 := fun x hx ↦ by
    have : 0 ≤ ε * ‖e x‖ ^ 2 := mul_nonneg (le_of_lt hε) (sq_nonneg _)
    linarith [hEm x hx]
  have hle := posIndex_add_finrank_le_of_negSemiDef B Em hEm_neg
  have hEm0 : Module.finrank ℝ Em = 0 := by omega
  have hEp_dim : Module.finrank ℝ Ep = Module.finrank ℝ E := by omega
  have hEp_top : Ep = ⊤ := Submodule.eq_top_of_finrank_eq hEp_dim
  intro x hne
  have hx : x ∈ Ep := by rw [hEp_top]; trivial
  have hnorm : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hne))
  linarith [hEp x hx, mul_pos hε hnorm]

/-- Positive definiteness on all of `E` implies `posIndex B = finrank E`. -/
lemma posIndex_eq_finrank_of_posDef {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hpos : ∀ x : E, x ≠ 0 → 0 < B x x) :
    posIndex B = Module.finrank ℝ E := by
  apply le_antisymm (posIndex_le_finrank B)
  have h := finrank_le_posIndex_of_posDef B ⊤ (fun x _ hne ↦ hpos x hne)
  rwa [finrank_top] at h

/-- Orthogonal additivity of `posIndex` for a complementary orthogonal decomposition `W₁ ⊥ W₂`. -/
theorem posIndex_orth_decomp {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (W₁ W₂ : Submodule ℝ E) (hcompl : IsCompl W₁ W₂)
    (horth : ∀ x ∈ W₁, ∀ y ∈ W₂, B x y = 0) :
    posIndex B = posIndex (restrictForm B W₁) + posIndex (restrictForm B W₂) := by
  have hnd₁ : ∀ x : W₁, (∀ y : W₁, restrictForm B W₁ x y = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext; apply hnd x.1; intro z
    have hz : z ∈ W₁ ⊔ W₂ := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hz
    have h1 : B x.1 y₁ = 0 := hx ⟨y₁, hy₁⟩
    rw [map_add, h1, horth x.1 x.2 y₂ hy₂, add_zero]
  have hnd₂ : ∀ x : W₂, (∀ y : W₂, restrictForm B W₂ x y = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext; apply hnd x.1; intro z
    have hz : z ∈ W₁ ⊔ W₂ := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hz
    have h2 : B x.1 y₂ = 0 := hx ⟨y₂, hy₂⟩
    rw [map_add, hsym x.1 y₁, horth y₁ hy₁ x.1 x.2, h2, zero_add]
  have hsuper : ∀ (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ),
      (∀ x ∈ W₁, ∀ y ∈ W₂, C x y = 0) → (∀ x y, C x y = C y x) →
      posIndex (restrictForm C W₁) + posIndex (restrictForm C W₂) ≤ posIndex C := by
    intro C hCorth hCsym
    obtain ⟨P₁, hP₁fin, hP₁pos⟩ := Nat.sSup_mem (posIndex_nonempty (restrictForm C W₁))
      (posIndex_bddAbove (restrictForm C W₁))
    obtain ⟨P₂, hP₂fin, hP₂pos⟩ := Nat.sSup_mem (posIndex_nonempty (restrictForm C W₂))
      (posIndex_bddAbove (restrictForm C W₂))
    let Q₁ : Submodule ℝ E := P₁.map W₁.subtype
    let Q₂ : Submodule ℝ E := P₂.map W₂.subtype
    have hdisj : Q₁ ⊓ Q₂ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro x ⟨⟨y₁, _, rfl⟩, ⟨y₂, _, hy₂⟩⟩
      have hy₂' : (y₂ : E) = (y₁ : E) := hy₂
      have hmem : (y₁ : E) ∈ W₁ ⊓ W₂ := ⟨y₁.2, by rw [← hy₂']; exact y₂.2⟩
      rw [hcompl.inf_eq_bot] at hmem; exact hmem
    have hdimQ : Module.finrank ℝ (Q₁ ⊔ Q₂ : Submodule ℝ E) =
        posIndex (restrictForm C W₁) + posIndex (restrictForm C W₂) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq Q₁ Q₂
      have hQ₁ : Module.finrank ℝ Q₁ = Module.finrank ℝ P₁ :=
        Submodule.finrank_map_subtype_eq W₁ P₁
      have hQ₂ : Module.finrank ℝ Q₂ = Module.finrank ℝ P₂ :=
        Submodule.finrank_map_subtype_eq W₂ P₂
      rw [hdisj, finrank_bot, add_zero, hQ₁, hQ₂, hP₁fin, hP₂fin] at h
      exact h
    rw [← hdimQ]
    refine finrank_le_posIndex_of_posDef C (Q₁ ⊔ Q₂) ?_
    intro x hx hne
    obtain ⟨z₁, ⟨y₁, hy₁, rfl⟩, z₂, ⟨y₂, hy₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
    change 0 < C (y₁.1 + y₂.1) (y₁.1 + y₂.1)
    have h12 : C y₁.1 y₂.1 = 0 := hCorth y₁.1 y₁.2 y₂.1 y₂.2
    have h21 : C y₂.1 y₁.1 = 0 := by rw [hCsym]; exact h12
    have hexp : C (y₁.1 + y₂.1) (y₁.1 + y₂.1) = C y₁.1 y₁.1 + C y₂.1 y₂.1 := by
      simp [map_add, h12, h21]
    rw [hexp]
    by_cases hy₁0 : y₁ = 0
    · have hy₂0 : y₂ ≠ 0 := by
        intro h2; apply hne; simp [hy₁0, h2]
      have h2 := hP₂pos y₂ hy₂ hy₂0
      simp only [restrictForm, LinearMap.compl₁₂_apply, Submodule.coe_subtype] at h2
      rw [hy₁0]; simpa using h2
    · have h1 := hP₁pos y₁ hy₁ hy₁0
      simp only [restrictForm, LinearMap.compl₁₂_apply, Submodule.coe_subtype] at h1
      by_cases hy₂0 : y₂ = 0
      · rw [hy₂0]; simpa using h1
      · have h2 := hP₂pos y₂ hy₂ hy₂0
        simp only [restrictForm, LinearMap.compl₁₂_apply, Submodule.coe_subtype] at h2
        linarith
  have hpos := hsuper B horth hsym
  have hneg := hsuper (-B) (fun x hx y hy ↦ by simp [horth x hx y hy])
    (fun x y ↦ by simp [hsym x y])
  have hsumE := posIndex_add_neg B hsym hnd
  have hsum1 := posIndex_add_neg (restrictForm B W₁) (fun x y ↦ hsym x.1 y.1) hnd₁
  have hsum2 := posIndex_add_neg (restrictForm B W₂) (fun x y ↦ hsym x.1 y.1) hnd₂
  have hfin : Module.finrank ℝ W₁ + Module.finrank ℝ W₂ = Module.finrank ℝ E := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
    exact h.symm
  have hneg_r1 : restrictForm (-B) W₁ = -restrictForm B W₁ := by ext x y; simp [restrictForm]
  have hneg_r2 : restrictForm (-B) W₂ = -restrictForm B W₂ := by ext x y; simp [restrictForm]
  rw [hneg_r1, hneg_r2] at hneg
  omega

/-- Signature of a nondegenerate symmetric form `B` with a totally isotropic subspace `I` such that
`B` is positive definite on a complement `W` of `I` in `I^⊥`:
`posIndex B = finrank E - finrank I`. -/
theorem posIndex_of_isotropic_posDef_comp {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0)
    (I Iperp W : Submodule ℝ E)
    (_hI_le : I ≤ Iperp)
    (hIperp_def : ∀ x, x ∈ Iperp ↔ ∀ y ∈ I, B x y = 0)
    (hI_iso : ∀ x ∈ I, ∀ y ∈ I, B x y = 0)
    (hW_le : W ≤ Iperp)
    (hIW_sup : I ⊔ W = Iperp)
    (hW_pos : ∀ x ∈ W, x ≠ 0 → 0 < B x x) :
    posIndex B = Module.finrank ℝ E - Module.finrank ℝ I := by
  have hIperp_dim : Module.finrank ℝ Iperp + Module.finrank ℝ I = Module.finrank ℝ E := by
    let φ : E →ₗ[ℝ] Module.Dual ℝ I :=
      { toFun := fun x ↦ (B x).comp I.subtype
        map_add' := fun x y ↦ by ext z; simp
        map_smul' := fun r x ↦ by ext z; simp }
    have hker : LinearMap.ker φ = Iperp := by
      ext x
      simp only [LinearMap.mem_ker, hIperp_def, φ, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro hx y hy
        have h := LinearMap.congr_fun hx ⟨y, hy⟩
        simpa using h
      · intro hx; ext ⟨y, hy⟩; simpa using hx y hy
    have hsurj : Function.Surjective φ := by
      have hB_inj : Function.Injective B := by
        intro x₁ x₂ h
        apply sub_eq_zero.mp; apply hnd; intro z
        rw [map_sub, LinearMap.sub_apply, h, sub_self]
      have hB_surj : Function.Surjective B :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          Subspace.dual_finrank_eq.symm).mp hB_inj
      obtain ⟨J, hIJ⟩ := Submodule.exists_isCompl I
      intro f
      let fE : Module.Dual ℝ E := f.comp (Submodule.projectionOnto I J hIJ)
      obtain ⟨x, hx⟩ := hB_surj fE
      refine ⟨x, ?_⟩
      ext ⟨y, hy⟩
      change B x y = f ⟨y, hy⟩
      rw [hx]
      exact congrArg f (Submodule.projectionOnto_apply_left hIJ ⟨y, hy⟩)
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
    omega
  -- Upper bound on `posIndex (-B)`: `B` is positive semidefinite on `Iperp = I ⊔ W`
  have hIperp_nonneg : ∀ x ∈ Iperp, 0 ≤ B x x := by
    intro x hx
    rw [← hIW_sup] at hx
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    have huw : B u w = 0 := by rw [hsym]; exact (hIperp_def w).mp (hW_le hw) u hu
    have hwu : B w u = 0 := (hIperp_def w).mp (hW_le hw) u hu
    have huu : B u u = 0 := hI_iso u hu u hu
    have hexp : B (u + w) (u + w) = B w w := by simp [map_add, huu, huw, hwu]
    rw [hexp]
    by_cases hw0 : w = 0
    · subst hw0; simp
    · exact le_of_lt (hW_pos w hw hw0)
  have hneg_le : posIndex (-B) + Module.finrank ℝ Iperp ≤ Module.finrank ℝ E :=
    posIndex_add_finrank_le_of_negSemiDef (-B) Iperp fun x hx ↦ by
      simp only [LinearMap.neg_apply, neg_nonpos]; exact hIperp_nonneg x hx
  -- Lower bound on `posIndex (-B)` = upper bound on `posIndex B`: `B` is `0` on `I`
  have hpos_le : posIndex B + Module.finrank ℝ I ≤ Module.finrank ℝ E :=
    posIndex_add_finrank_le_of_negSemiDef B I fun x hx ↦ le_of_eq (hI_iso x hx x hx)
  have hsum := posIndex_add_neg B hsym hnd
  omega

/-- Every bilinear form on `EuclideanSpace ℝ (Fin n)` satisfies `|C v v| ≤ M * ‖v‖^2`. -/
private lemma exists_bilin_norm_sq_bound {n : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : EuclideanSpace ℝ (Fin n), |C v v| ≤ M * ‖v‖ ^ 2 := by
  let std : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  let M : ℝ := ∑ i : Fin n, ∑ j : Fin n, |C (std i) (std j)|
  refine ⟨M, Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _, fun v ↦ ?_⟩
  have hv : v = ∑ i : Fin n, WithLp.ofLp v i • std i := by
    ext k
    simp [std, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
  have hnorm : ‖v‖ ^ 2 = ∑ i : Fin n, (WithLp.ofLp v i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hC : C v v = ∑ i : Fin n, ∑ j : Fin n,
      (WithLp.ofLp v i * WithLp.ofLp v j) * C (std i) (std j) := by
    have h1 : C v = ∑ i : Fin n, WithLp.ofLp v i • C (std i) := by
      conv_lhs => rw [hv]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul C _ _
    rw [h1, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [LinearMap.smul_apply, smul_eq_mul]
    conv_lhs => arg 2; rw [hv]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [hC]
  calc |∑ i : Fin n, ∑ j : Fin n, (WithLp.ofLp v i * WithLp.ofLp v j) * C (std i) (std j)|
      ≤ ∑ i : Fin n, |∑ j : Fin n, (WithLp.ofLp v i * WithLp.ofLp v j) * C (std i) (std j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |(WithLp.ofLp v i * WithLp.ofLp v j) * C (std i) (std j)| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖v‖ ^ 2 * |C (std i) (std j)| := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hsq : ∀ k : Fin n, (WithLp.ofLp v k) ^ 2 ≤ ‖v‖ ^ 2 := fun k ↦ by
          rw [hnorm]
          exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (WithLp.ofLp v m)) (Finset.mem_univ k)
        have hprod : |WithLp.ofLp v i| * |WithLp.ofLp v j| ≤ ‖v‖ ^ 2 := by
          have h2 : 2 * (|WithLp.ofLp v i| * |WithLp.ofLp v j|) ≤
              |WithLp.ofLp v i| ^ 2 + |WithLp.ofLp v j| ^ 2 := by
            nlinarith [sq_nonneg (|WithLp.ofLp v i| - |WithLp.ofLp v j|)]
          rw [sq_abs, sq_abs] at h2
          linarith [hsq i, hsq j]
        exact mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
    _ = M * ‖v‖ ^ 2 := by
        simp only [M, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Constancy of `posIndex` along a nondegenerate symmetric affine pencil `t ↦ A + t • C` on a
preconnected subset `S ⊆ ℝ`. -/
theorem posIndex_const_of_nondegen_affine {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] (A C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hAsym : ∀ x y, A x y = A y x) (hCsym : ∀ x y, C x y = C y x)
    (S : Set ℝ) (hS : IsPreconnected S)
    (hnd : ∀ t ∈ S, ∀ x, (∀ y, (A + t • C) x y = 0) → x = 0) :
    ∀ t₁ ∈ S, ∀ t₂ ∈ S, posIndex (A + t₁ • C) = posIndex (A + t₂ • C) := by
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
  obtain ⟨M, hM0, hM⟩ :=
    exists_bilin_norm_sq_bound (C.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap)
  have hCbound : ∀ x : E, |C x x| ≤ M * ‖e x‖ ^ 2 := fun x ↦ by
    have h := hM (e x)
    simpa [LinearMap.compl₁₂_apply] using h
  have hloc : ∀ t₀ ∈ S, ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ S, |t - t₀| < δ → posIndex (A + t • C) = posIndex (A + t₀ • C) := by
    intro t₀ ht₀
    have hsym0 : ∀ x y, (A + t₀ • C) x y = (A + t₀ • C) y x := fun x y ↦ by
      simp [hAsym, hCsym]
    obtain ⟨Ep, Em, ε, hεpos, hdim, hEp, hEm⟩ :=
      exists_spectral_split (A + t₀ • C) hsym0 (hnd t₀ ht₀)
    have hpi0 : posIndex (A + t₀ • C) = Module.finrank ℝ Ep := by
      have h1 : Module.finrank ℝ Ep ≤ posIndex (A + t₀ • C) :=
        finrank_le_posIndex_of_posDef _ Ep fun x hx hne ↦ by
          have hn : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hne))
          linarith [hEp x hx, mul_pos hεpos hn]
      have h2 : posIndex (A + t₀ • C) + Module.finrank ℝ Em ≤ Module.finrank ℝ E :=
        posIndex_add_finrank_le_of_negSemiDef _ Em fun x hx ↦ by
          have : 0 ≤ ε * ‖e x‖ ^ 2 := mul_nonneg (le_of_lt hεpos) (sq_nonneg _)
          linarith [hEm x hx]
      omega
    refine ⟨ε / (M + 1), div_pos hεpos (by linarith), fun t ht hdist ↦ ?_⟩
    have hdiff : ∀ x : E, (A + t • C) x x = (A + t₀ • C) x x + (t - t₀) * C x x := fun x ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
    have hpert : ∀ x : E, x ≠ 0 → |(t - t₀) * C x x| < ε * ‖e x‖ ^ 2 := fun x hne ↦ by
      have hn : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hne))
      have h1 : |(t - t₀) * C x x| = |t - t₀| * |C x x| := abs_mul _ _
      rw [h1]
      calc |t - t₀| * |C x x|
          ≤ |t - t₀| * (M * ‖e x‖ ^ 2) := mul_le_mul_of_nonneg_left (hCbound x) (abs_nonneg _)
        _ < (ε / (M + 1)) * ((M + 1) * ‖e x‖ ^ 2) := by
            have hM1 : M * ‖e x‖ ^ 2 < (M + 1) * ‖e x‖ ^ 2 := by nlinarith
            have hlt1 : |t - t₀| * (M * ‖e x‖ ^ 2) ≤ |t - t₀| * ((M + 1) * ‖e x‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (le_of_lt hM1) (abs_nonneg _)
            have hlt2 : |t - t₀| * ((M + 1) * ‖e x‖ ^ 2) <
                (ε / (M + 1)) * ((M + 1) * ‖e x‖ ^ 2) :=
              mul_lt_mul_of_pos_right hdist (mul_pos (by linarith) hn)
            exact lt_of_le_of_lt hlt1 hlt2
        _ = ε * ‖e x‖ ^ 2 := by field_simp
    have h1 : Module.finrank ℝ Ep ≤ posIndex (A + t • C) :=
      finrank_le_posIndex_of_posDef _ Ep fun x hx hne ↦ by
        have hlo := (abs_lt.mp (hpert x hne)).1
        linarith [hdiff x, hEp x hx]
    have h2 : posIndex (A + t • C) + Module.finrank ℝ Em ≤ Module.finrank ℝ E :=
      posIndex_add_finrank_le_of_negSemiDef _ Em fun x hx ↦ by
        by_cases h0 : x = 0
        · subst h0; simp
        · have hhi := (abs_lt.mp (hpert x h0)).2
          linarith [hdiff x, hEm x hx]
    omega
  intro t₁ ht₁ t₂ ht₂
  let δ : ∀ t ∈ S, ℝ := fun t ht ↦ (hloc t ht).choose
  have hδpos : ∀ t (ht : t ∈ S), 0 < δ t ht := fun t ht ↦ (hloc t ht).choose_spec.1
  have hδeq : ∀ t (ht : t ∈ S), ∀ s ∈ S, |s - t| < δ t ht →
      posIndex (A + s • C) = posIndex (A + t • C) := fun t ht ↦ (hloc t ht).choose_spec.2
  let U : Set ℝ := ⋃ (t : ℝ) (ht : t ∈ S) (_ : posIndex (A + t • C) = posIndex (A + t₁ • C)),
    Metric.ball t (δ t ht)
  let V : Set ℝ := ⋃ (t : ℝ) (ht : t ∈ S) (_ : posIndex (A + t • C) ≠ posIndex (A + t₁ • C)),
    Metric.ball t (δ t ht)
  have hUopen : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    Metric.isOpen_ball
  have hVopen : IsOpen V := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    Metric.isOpen_ball
  have hcov : S ⊆ U ∪ V := by
    intro t ht
    by_cases heq : posIndex (A + t • C) = posIndex (A + t₁ • C)
    · left
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, Set.mem_iUnion.mpr ⟨heq,
        Metric.mem_ball_self (hδpos t ht)⟩⟩⟩
    · right
      exact Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨ht, Set.mem_iUnion.mpr ⟨heq,
        Metric.mem_ball_self (hδpos t ht)⟩⟩⟩
  have hdisj : S ∩ (U ∩ V) = ∅ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro hs hsU hsV
    rcases Set.mem_iUnion.mp hsU with ⟨u, hsU⟩
    rcases Set.mem_iUnion.mp hsU with ⟨huS, hsU⟩
    rcases Set.mem_iUnion.mp hsU with ⟨huEq, hsu⟩
    rcases Set.mem_iUnion.mp hsV with ⟨v, hsV⟩
    rcases Set.mem_iUnion.mp hsV with ⟨hvS, hsV⟩
    rcases Set.mem_iUnion.mp hsV with ⟨hvNe, hsv⟩
    rw [Metric.mem_ball, Real.dist_eq] at hsu hsv
    have h1 := hδeq u huS s hs hsu
    have h2 := hδeq v hvS s hs hsv
    exact hvNe (by omega)
  have hU_ne : (S ∩ U).Nonempty :=
    ⟨t₁, ht₁, Set.mem_iUnion.mpr ⟨t₁, Set.mem_iUnion.mpr ⟨ht₁, Set.mem_iUnion.mpr ⟨rfl,
      Metric.mem_ball_self (hδpos t₁ ht₁)⟩⟩⟩⟩
  by_contra hne
  have hV_ne : (S ∩ V).Nonempty :=
    ⟨t₂, ht₂, Set.mem_iUnion.mpr ⟨t₂, Set.mem_iUnion.mpr ⟨ht₂, Set.mem_iUnion.mpr ⟨Ne.symm hne,
      Metric.mem_ball_self (hδpos t₂ ht₂)⟩⟩⟩⟩
  have hne_inter := hS U V hUopen hVopen hcov hU_ne hV_ne
  rw [hdisj] at hne_inter
  exact Set.not_nonempty_empty hne_inter

/-- If `B` is symmetric positive definite on finite-dimensional `E` and `A` is any bilinear form on
`E`, then `A + s • B` is positive definite for all sufficiently large `s`. -/
theorem exists_posDef_add_smul {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (A B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hBsym : ∀ x y, B x y = B y x)
    (hBpos : ∀ x : E, x ≠ 0 → 0 < B x x) :
    ∃ M : ℝ, ∀ s : ℝ, M ≤ s → ∀ x : E, x ≠ 0 → 0 < (A + s • B) x x := by
  let e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFun.trans
      (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
  have hBnd : ∀ x : E, (∀ y, B x y = 0) → x = 0 := fun x hx ↦ by
    by_contra hne; linarith [hBpos x hne, hx x]
  obtain ⟨Ep, Em, ε, hε, hdim, hEp, hEm⟩ := exists_spectral_split B hBsym hBnd
  have hEm0 : Module.finrank ℝ Em = 0 := by
    have h := posIndex_add_finrank_le_of_negSemiDef B Em fun x hx ↦ by
      have : 0 ≤ ε * ‖e x‖ ^ 2 := mul_nonneg (le_of_lt hε) (sq_nonneg _)
      linarith [hEm x hx]
    have hpi := posIndex_eq_finrank_of_posDef B hBpos
    omega
  have hEp_top : Ep = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  obtain ⟨MA, hMA0, hMA⟩ :=
    exists_bilin_norm_sq_bound (A.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap)
  refine ⟨(MA + 1) / ε, fun s hs x hne ↦ ?_⟩
  have hxEp : x ∈ Ep := by rw [hEp_top]; trivial
  have hB_lo : ε * ‖e x‖ ^ 2 ≤ B x x := hEp x hxEp
  have hA_hi : |A x x| ≤ MA * ‖e x‖ ^ 2 := by
    have h := hMA (e x); simpa [LinearMap.compl₁₂_apply] using h
  have hn : 0 < ‖e x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by simpa using hne))
  have hsε : MA + 1 ≤ s * ε := (div_le_iff₀ hε).mp hs
  have hs0 : 0 ≤ s := by
    have : 0 < s * ε := by linarith
    exact le_of_lt (pos_of_mul_pos_left this (le_of_lt hε))
  have h1 : -(MA * ‖e x‖ ^ 2) ≤ A x x := (abs_le.mp hA_hi).1
  have h2 : (MA + 1) * ‖e x‖ ^ 2 ≤ s * B x x := by
    calc (MA + 1) * ‖e x‖ ^ 2
        ≤ (s * ε) * ‖e x‖ ^ 2 := mul_le_mul_of_nonneg_right hsε (le_of_lt hn)
      _ = s * (ε * ‖e x‖ ^ 2) := by ring
      _ ≤ s * B x x := mul_le_mul_of_nonneg_left hB_lo hs0
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  linarith


end

end SoergelHodge
