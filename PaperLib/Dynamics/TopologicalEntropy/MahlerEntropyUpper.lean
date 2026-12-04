module

public import PaperLib.Dynamics.Algebraic.MahlerEntropy

import PaperLib.Dynamics.TopologicalEntropy.CirculantSpectral
import PaperLib.Dynamics.TopologicalEntropy.LawtonMahler
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Lind–Schmidt–Ward Upper Entropy Bound for Principal Algebraic Subshifts

This module proves the upper bound
$$h_{\mathrm{top}}(X_f, \mathbb{Z}^d) \le \log M(f)$$
for every $d \ge 1$ and every nonzero integer Laurent polynomial
$f \in R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$, without any megatheorem assumptions.

## Proof outline

1. **Finite-box subgroup $Z_n$ and torus packing** (`card_finset_le_of_separated_on_box`):
   decomposing $Q_n = E_n \sqcup B_n$ via the lexicographically largest exponent
   $m^* \in \mathrm{supp}(f)$, bounding the fiber size of $\varphi_n : Z_n \to \mathbb{T}^{B_n}$ by
   $|f_{m^*}|^{|E_n|}$, integrating disjoint shifted ellipsoids over $\mathbb{T}^{B_n}$, and
   bounding ellipsoid volume via `volume_ellipsoid_ge` and the spectral/Schur bounds from
   `PaperLib.Dynamics.TopologicalEntropy.CirculantSpectral`.
2. **Riemann sum and dominated convergence**
   (`zdTopologicalEntropy_principalSubshift_le_log_mahlerMeasure`):
   letting $n \to \infty$ for fixed $\eta > 0$ via `tendsto_riemann_sum_torus`, then letting
   $\eta \downarrow 0^+$ via `tendsto_log_norm_sq_add_eta`.

## References

- D. Lind, K. Schmidt, and T. Ward, *Mahler measure and entropy for commuting automorphisms of
  compact groups*, Invent. Math. **101** (1990), no. 3, 593–629, Theorem 3.1,
  DOI: `10.1007/BF01231517`.
- K. Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995, Theorem 18.1, ISBN: `978-3-7643-5174-8`.
-/

public section

open Filter Function MeasureTheory Set Topology UniformSpace UnitAddTorus
open scoped BigOperators ENNReal NNReal Matrix Uniformity

namespace PaperLib.Dynamics.TopologicalEntropy

open _root_.Dynamics

/-! ### Section 1: Finite-Box Subgroup, Fiber Bound, and Ellipsoid Torus Packing -/

section FiniteBoxPacking

private lemma posSemidef_transpose_mul_self {α β : Type*} [Fintype α] [Finite β]
    (A : Matrix α β ℝ) : (Aᵀ * A).PosSemidef := by
  have _ : Fintype β := Fintype.ofFinite β
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((A *ᵥ x) i)

private lemma posSemidef_mul_transpose_self {α β : Type*} [Finite α] [Fintype β]
    (A : Matrix α β ℝ) : (A * Aᵀ).PosSemidef := by
  simpa [Matrix.transpose_transpose] using posSemidef_transpose_mul_self Aᵀ

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.sqrt x ^ k = Real.sqrt (x ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx k)]

private lemma toLex_shift_lt {d : ℕ} {a b c : Fin d → ℤ} (hab : toLex a < toLex b) :
    toLex c < toLex (b + c - a) := by
  change ∃ i : Fin d, (∀ j : Fin d, j < i → a j = b j) ∧ a i < b i at hab
  change ∃ i : Fin d, (∀ j : Fin d, j < i → c j = (b + c - a) j) ∧ c i < (b + c - a) i
  obtain ⟨i, heq, hlt⟩ := hab
  refine ⟨i, fun j hj ↦ ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply]
    have := heq j hj
    linarith
  · simp only [Pi.sub_apply, Pi.add_apply]
    linarith

private lemma det_toeplitz_mul_transpose_le_circulant {d n D : ℕ} [NeZero n]
    {f : LaurentPolynomialZ d}
    (hsupp : ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ m i)
    (hD : ∀ m ∈ f.coeff.support, ∀ i : Fin d, (m i).toNat ≤ D)
    {η : ℝ} (hη : 0 < η) :
    let Qm := {g : Fin d → ℤ // g ∈ zdCube d (n - D)}
    let Qn := {g : Fin d → ℤ // g ∈ zdCube d n}
    let T : Matrix Qm Qn ℝ := fun g h ↦ (f.coeff (h.1 - g.1) : ℝ)
    (T * Tᵀ).det * η ^ (n ^ d - (n - D) ^ d) ≤
      (circulantMat d f n * (circulantMat d f n)ᵀ +
        η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).det := by
  classical
  intro Qm Qn T
  have hadd_mem : ∀ (g : Fin d → ℤ), g ∈ zdCube d (n - D) → ∀ m ∈ f.coeff.support,
      g + m ∈ zdCube d n := fun g hg m hm ↦ mem_zdCube.mpr fun i ↦ by
    have hgi := mem_zdCube.mp hg i
    have hm0 := hsupp m hm i
    have hmD := hD m hm i
    simp only [Pi.add_apply]
    omega
  have hcard_Qm : Fintype.card Qm = (n - D) ^ d := by simp [Qm, Fintype.card_coe, card_zdCube]
  let toZMod : Qn ≃ (Fin d → ZMod n) :=
    { toFun := fun h i ↦ (h.1 i : ZMod n)
      invFun := fun k ↦ ⟨fun i ↦ ((k i).val : ℤ), mem_zdCube.mpr fun i ↦
        ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr (k i).val_lt⟩⟩
      left_inv := fun h ↦ Subtype.ext <| funext fun i ↦ by
        have hi := mem_zdCube.mp h.2 i
        have hval : ((h.1 i : ZMod n).val : ℤ) = h.1 i := by
          have h1 : (h.1 i : ZMod n) = ((h.1 i).toNat : ZMod n) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hi.1]
          rw [h1, ZMod.val_natCast_of_lt (by omega)]
          exact Int.toNat_of_nonneg hi.1
        exact hval
      right_inv := fun k ↦ funext fun i ↦ by simp }
  have hT_eq_circ : ∀ (g : Qm) (h : Qn),
      T g h = circulantMat d f n (fun i ↦ (g.1 i : ZMod n)) (toZMod h) := fun g h ↦ by
    rw [circulantMat_apply]
    simp only [T, Finsupp.sum, toZMod, Equiv.coe_fn_mk]
    by_cases hmem : h.1 - g.1 ∈ f.coeff.support
    · rw [Finset.sum_eq_single (h.1 - g.1)]
      · have heq : (fun i ↦ (h.1 i : ZMod n)) =
            (fun i ↦ (g.1 i : ZMod n)) + fun i ↦ ((h.1 - g.1) i : ZMod n) := by
          ext i; simp [Pi.add_apply]
        simp [heq]
      · intro m hm hne
        have hneZ : (fun i ↦ (h.1 i : ZMod n)) ≠
            (fun i ↦ (g.1 i : ZMod n)) + fun i ↦ (m i : ZMod n) := by
          intro heq
          have hsum_mem := hadd_mem g.1 g.2 m hm
          have heq_qn : toZMod h = toZMod ⟨g.1 + m, hsum_mem⟩ := by
            ext i; simpa [toZMod, Pi.add_apply] using congrFun heq i
          have hgh := congrArg Subtype.val (toZMod.injective heq_qn)
          exact hne (by
            ext i; have := congrFun hgh i
            simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith)
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hneZ
      · intro hnot; exact absurd hmem hnot
    · rw [Finsupp.notMem_support_iff.mp hmem, Int.cast_zero]
      symm; refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hneZ : (fun i ↦ (h.1 i : ZMod n)) ≠
          (fun i ↦ (g.1 i : ZMod n)) + fun i ↦ (m i : ZMod n) := by
        intro heq
        have hsum_mem := hadd_mem g.1 g.2 m hm
        have heq_qn : toZMod h = toZMod ⟨g.1 + m, hsum_mem⟩ := by
          ext i; simpa [toZMod, Pi.add_apply] using congrFun heq i
        have hgh := congrArg Subtype.val (toZMod.injective heq_qn)
        exact hmem (by
          convert hm using 1; ext i; have := congrFun hgh i
          simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linarith)
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hneZ
  let Mfull : Matrix (Fin d → ZMod n) (Fin d → ZMod n) ℝ :=
    circulantMat d f n * (circulantMat d f n)ᵀ + η • (1 : Matrix (Fin d → ZMod n) _ ℝ)
  let QmComp := {h : Qn // h.1 ∉ zdCube d (n - D)}
  let eQm : Qm ⊕ QmComp ≃ (Fin d → ZMod n) :=
    { toFun := Sum.elim
        (fun g ↦ fun i ↦ (g.1 i : ZMod n))
        (fun b ↦ toZMod b.1)
      invFun := fun k ↦
        let h := toZMod.symm k
        if hh : h.1 ∈ zdCube d (n - D) then Sum.inl ⟨h.1, hh⟩
        else Sum.inr ⟨h, hh⟩
      left_inv := by
        rintro (g | b)
        · have hg_qn : g.1 ∈ zdCube d n := zdCube_mono (Nat.sub_le n D) g.2
          have hsymm : toZMod.symm (fun i ↦ (g.1 i : ZMod n)) = ⟨g.1, hg_qn⟩ :=
            toZMod.symm_apply_eq.mpr rfl
          simp [hsymm, g.2]
        · simp [b.2]
      right_inv := fun k ↦ by
        by_cases hh : (toZMod.symm k).1 ∈ zdCube d (n - D)
        · simp only [hh, ↓reduceDIte, Sum.elim_inl]
          exact toZMod.apply_symm_apply k
        · simp only [hh, ↓reduceDIte, Sum.elim_inr]
          exact toZMod.apply_symm_apply k }
  have hcard_comp : Fintype.card QmComp = n ^ d - (n - D) ^ d := by
    have h1 := Fintype.card_congr eQm
    rw [Fintype.card_sum, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ZMod.card, hcard_Qm] at h1
    omega
  let M2 : Matrix (Qm ⊕ QmComp) (Qm ⊕ QmComp) ℝ := Mfull.submatrix eQm eQm
  have hM2_det : M2.det = Mfull.det := Matrix.det_submatrix_equiv_self eQm Mfull
  have hM2_psd : (M2 - η • (1 : Matrix (Qm ⊕ QmComp) (Qm ⊕ QmComp) ℝ)).PosSemidef := by
    have hfull_psd : (Mfull - η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).PosSemidef := by
      simpa [Mfull] using posSemidef_mul_transpose_self (circulantMat d f n)
    have hsub := hfull_psd.submatrix eQm
    convert hsub using 1
    ext i j; by_cases hij : i = j <;> simp [M2, hij, eQm.injective.eq_iff]
  let A2 : Matrix Qm Qm ℝ := M2.submatrix Sum.inl Sum.inl
  let B2 : Matrix Qm QmComp ℝ := M2.submatrix Sum.inl Sum.inr
  let D2 : Matrix QmComp QmComp ℝ := M2.submatrix Sum.inr Sum.inr
  have hM2_fromBlocks : M2 = Matrix.fromBlocks A2 B2 B2ᵀ D2 := by
    have hMfull_symm : Mfullᵀ = Mfull := by
      simp [Mfull, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_smul,
        Matrix.transpose_one]
    ext (i | i) (j | j)
    · rfl
    · rfl
    · simp only [Matrix.fromBlocks_apply₂₁, B2, M2, Matrix.transpose_apply, Matrix.submatrix_apply]
      exact congrFun (congrFun hMfull_symm _) _
    · rfl
  have hA2_eq : A2 = T * Tᵀ + η • (1 : Matrix Qm Qm ℝ) := by
    ext g₁ g₂
    simp only [A2, M2, Mfull, Matrix.submatrix_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eQm,
      Equiv.coe_fn_mk, Sum.elim_inl]
    congr 1
    · rw [← Equiv.sum_comp toZMod]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [hT_eq_circ g₁ h, hT_eq_circ g₂ h]
    · have hiff : (fun i ↦ (g₁.1 i : ZMod n)) = (fun i ↦ (g₂.1 i : ZMod n)) ↔ g₁ = g₂ := by
        constructor
        · intro heq
          have h1 : g₁.1 ∈ zdCube d n := zdCube_mono (Nat.sub_le n D) g₁.2
          have h2 : g₂.1 ∈ zdCube d n := zdCube_mono (Nat.sub_le n D) g₂.2
          have := congrArg Subtype.val
            (toZMod.injective (a₁ := ⟨g₁.1, h1⟩) (a₂ := ⟨g₂.1, h2⟩) heq)
          exact Subtype.ext this
        · rintro rfl; rfl
      by_cases h : g₁ = g₂ <;> simp [h, hiff]
  rw [hM2_fromBlocks] at hM2_psd hM2_det
  have hschur := det_mul_pow_le_det_fromBlocks hη hM2_psd
  rw [hM2_det, hA2_eq, hcard_comp] at hschur
  have hmono := det_le_det_add_smul_one (posSemidef_mul_transpose_self T) hη.le
  exact (mul_le_mul_of_nonneg_right hmono (by positivity)).trans hschur

private lemma card_finset_le_of_separated_on_box {d n D : ℕ} [NeZero n]
    {f : LaurentPolynomialZ d} (hf : f ≠ 0)
    (hsupp : ∀ m ∈ f.coeff.support, ∀ i : Fin d, 0 ≤ m i)
    (hD : ∀ m ∈ f.coeff.support, ∀ i : Fin d, (m i).toNat ≤ D)
    (hDn : D < n) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (η : ℝ) (hη : 0 < η) :
    ∃ F : Finset (PrincipalSubshift d f),
      (∀ x : PrincipalSubshift d f, ∃ y ∈ F,
        ∀ g : {g : Fin d → ℤ // g ∈ zdCube d n},
          dist (x.1 (Multiplicative.ofAdd g.1)) (y.1 (Multiplicative.ofAdd g.1)) < δ) ∧
      (F.card : ℝ) ≤
        Real.sqrt ((circulantMat d f n * (circulantMat d f n)ᵀ +
          η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).det) *
          (Real.sqrt ((n ^ d - (n - D) ^ d : ℕ) + 1) / (δ / 2 * Real.sqrt η)) ^
            (n ^ d - (n - D) ^ d) := by
  classical
  let Qn := {g : Fin d → ℤ // g ∈ zdCube d n}
  -- Lexicographically largest exponent in support of f
  let suppLex : Finset (Lex (Fin d → ℤ)) := f.coeff.support.image toLex
  have hsupp_ne : suppLex.Nonempty := by
    obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr
      fun h0 ↦ hf (AddMonoidAlgebra.coeff_eq_zero.mp h0)
    exact ⟨toLex m₀, Finset.mem_image_of_mem _ hm₀⟩
  let mStarLex : Lex (Fin d → ℤ) := suppLex.max' hsupp_ne
  let mStar : Fin d → ℤ := ofLex mStarLex
  have hmStar_mem : mStar ∈ f.coeff.support := by
    obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.mp (Finset.max'_mem suppLex hsupp_ne)
    have hmeq' : m = mStar := by
      simpa [mStar, mStarLex] using congrArg ofLex hmeq
    rwa [← hmeq']
  have hmStar_max : ∀ m ∈ f.coeff.support, toLex m ≤ toLex mStar := fun m hm ↦ by
    have : toLex m ≤ mStarLex := Finset.le_max' suppLex (toLex m) (Finset.mem_image_of_mem _ hm)
    simpa [mStar] using this
  let cStar : ℤ := f.coeff mStar
  have hcStar_ne : cStar ≠ 0 := Finsupp.mem_support_iff.mp hmStar_mem
  have hadd_mem : ∀ (g : Fin d → ℤ), g ∈ zdCube d (n - D) → ∀ m ∈ f.coeff.support,
      g + m ∈ zdCube d n := fun g hg m hm ↦ mem_zdCube.mpr fun i ↦ by
    have hgi := mem_zdCube.mp hg i
    have hm0 := hsupp m hm i
    have hmD := hD m hm i
    simp only [Pi.add_apply]
    omega
  -- Partition Qn into E (g + mStar for g ∈ Q_{n-D}) and B = Qn \ E
  let Qm := {g : Fin d → ℤ // g ∈ zdCube d (n - D)}
  let Bn := {h : Qn // h.1 - mStar ∉ zdCube d (n - D)}
  have hcard_Qn : Fintype.card Qn = n ^ d := by simp [Qn, Fintype.card_coe, card_zdCube]
  have hcard_Qm : Fintype.card Qm = (n - D) ^ d := by simp [Qm, Fintype.card_coe, card_zdCube]
  let eSplit : Qm ⊕ Bn ≃ Qn :=
    { toFun := Sum.elim
        (fun g ↦ ⟨g.1 + mStar, hadd_mem g.1 g.2 mStar hmStar_mem⟩)
        (fun b ↦ b.1)
      invFun := fun h ↦
        if hh : h.1 - mStar ∈ zdCube d (n - D) then Sum.inl ⟨h.1 - mStar, hh⟩
        else Sum.inr ⟨h, hh⟩
      left_inv := by
        rintro (g | b)
        · simp [g.2]
        · simp [b.2]
      right_inv := fun h ↦ by
        by_cases hh : h.1 - mStar ∈ zdCube d (n - D)
        · simp [hh]
        · simp [hh] }
  have hcard_Bn : Fintype.card Bn = n ^ d - (n - D) ^ d := by
    have h := Fintype.card_congr eSplit
    rw [Fintype.card_sum, hcard_Qn, hcard_Qm] at h
    omega
  -- Finite-box subgroup Z_n ⊆ (Qn → UnitAddCircle)
  let Zn : AddSubgroup (Qn → UnitAddCircle) :=
    { carrier := {y | ∀ g : Qm,
        ∑ m ∈ f.coeff.support.attach,
          f.coeff m.1 • y ⟨g.1 + m.1, hadd_mem g.1 g.2 m.1 m.2⟩ = 0}
      zero_mem' := fun g ↦ by simp
      add_mem' := fun hx hy g ↦ by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hx g, hy g, add_zero]
      neg_mem' := fun hx g ↦ by
        simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hx g, neg_zero] }
  -- Fiber cardinality bound: |ker(Zn → (Bn → UnitAddCircle))| ≤ |cStar| ^ |Qm|
  let phi : Zn →+ (Bn → UnitAddCircle) :=
    { toFun := fun z b ↦ z.1 b.1
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  -- Sort Qm in lexicographic order via the global LinearOrder on Lex (Fin d → ℤ)
  let QmLex : Finset (Lex (Fin d → ℤ)) := (Finset.univ : Finset Qm).image fun g ↦ toLex g.1
  let Llex : List (Lex (Fin d → ℤ)) := QmLex.sort (· ≤ ·)
  have hQmLex_card : QmLex.card = Fintype.card Qm := by
    rw [Finset.card_image_of_injective _ (fun g₁ g₂ h ↦ Subtype.ext (toLex.injective h)),
      Finset.card_univ]
  have hLlex_len : Llex.length = Fintype.card Qm := by
    rw [Finset.length_sort, hQmLex_card]
  have hLlex_nodup : Llex.Nodup := Finset.sort_nodup _ _
  have hLlex_mem_Qm : ∀ x ∈ Llex, ofLex x ∈ zdCube d (n - D) := fun x hx ↦ by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hx)
    exact g.2
  have hLlex_sorted : Llex.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hLlex_strict : ∀ (i j : ℕ) (hi : i < Llex.length) (hj : j < Llex.length),
      i < j → Llex[i] < Llex[j] := fun i j hi hj hij ↦
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hLlex_sorted i j hi hj hij)
      (fun h ↦ hij.ne ((List.Nodup.getElem_inj_iff hLlex_nodup).mp h))
  let L : List Qm := Llex.attach.map fun x ↦ ⟨ofLex x.1, hLlex_mem_Qm x.1 x.2⟩
  have hL_len : L.length = Fintype.card Qm := by simp [L, hLlex_len]
  have hL_get : ∀ (j : ℕ) (hj : j < L.length),
      toLex (L[j]).1 = Llex[j]'(by simpa [hL_len, hLlex_len] using hj) := fun j hj ↦ by
    simp [L]
  have hL_mem : ∀ g : Qm, g ∈ L := fun g ↦ by
    have hx : toLex g.1 ∈ Llex :=
      (Finset.mem_sort _).mpr (Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩)
    exact List.mem_map.mpr ⟨⟨toLex g.1, hx⟩, List.mem_attach _ _, Subtype.ext rfl⟩
  have hL_strict : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
      i < j → toLex (L[i]).1 < toLex (L[j]).1 := fun i j hi hj hij ↦ by
    rw [hL_get i hi, hL_get j hj]
    exact hLlex_strict i j (by simpa [hL_len, hLlex_len] using hi)
      (by simpa [hL_len, hLlex_len] using hj) hij
  have hker_card : ∀ b₀ : Bn → UnitAddCircle,
      ∀ S : Finset Zn, (∀ z ∈ S, phi z = b₀) → S.card ≤ cStar.natAbs ^ Fintype.card Qm := by
    intro b₀ S hS
    let pref : (k : ℕ) → Zn → (Fin k → UnitAddCircle) :=
      fun k z j ↦
        if hj : j.val < L.length then
          let g := L[j.val]
          z.1 ⟨g.1 + mStar, hadd_mem g.1 g.2 mStar hmStar_mem⟩
        else 0
    have hpref_card : ∀ k : ℕ, k ≤ L.length →
        (S.image (pref k)).card ≤ cStar.natAbs ^ k := by
      intro k hk
      induction k with
      | zero =>
        have hsub : S.image (pref 0) ⊆ {Fin.elim0} := by
          intro v _; simp only [Finset.mem_singleton]; ext j; exact j.elim0
        exact (Finset.card_le_card hsub).trans (by simp)
      | succ k ih =>
        have hk' : k ≤ L.length := Nat.le_of_succ_le hk
        let gk : Qm := L[k]
        let restrict : (Fin (k + 1) → UnitAddCircle) → (Fin k → UnitAddCircle) :=
          fun v j ↦ v j.castSucc
        have himg_eq : (S.image (pref (k + 1))).image restrict = S.image (pref k) := by
          ext v
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
            refine ⟨z, hz, ?_⟩
            ext j; simp [restrict, pref, Nat.lt_of_lt_of_le j.isLt hk']
          · rintro ⟨z, hz, rfl⟩
            refine ⟨pref (k + 1) z, ⟨z, hz, rfl⟩, ?_⟩
            ext j; simp [restrict, pref, Nat.lt_of_lt_of_le j.isLt hk']
        have hfiber_le : ∀ v ∈ S.image (pref k),
            ((S.image (pref (k + 1))).filter (fun w ↦ restrict w = v)).card ≤ cStar.natAbs := by
          intro v hv
          let fib := (S.image (pref (k + 1))).filter (fun w ↦ restrict w = v)
          by_cases hne : fib.Nonempty
          · obtain ⟨w₀, hw₀⟩ := hne
            obtain ⟨z₀, hz₀, hw₀_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw₀).1
            let lastVal : (Fin (k + 1) → UnitAddCircle) → UnitAddCircle :=
              fun w ↦ w (Fin.last k) - w₀ (Fin.last k)
            have hinj : Set.InjOn lastVal (fib : Set (Fin (k + 1) → UnitAddCircle)) := by
              intro w₁ hw₁ w₂ hw₂ heq
              have h1 := (Finset.mem_filter.mp hw₁).2
              have h2 := (Finset.mem_filter.mp hw₂).2
              ext j
              refine Fin.lastCases ?_ (fun i ↦ ?_) j
              · exact sub_left_inj.mp heq
              · exact congrFun (h1.trans h2.symm) i
            have hmem_tors : ∀ w ∈ fib,
                lastVal w ∈ (TorusTorsionSubgroup cStar : Set UnitAddCircle) := by
              intro w hw
              obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
              have hrest : restrict (pref (k + 1) z) = restrict (pref (k + 1) z₀) := by
                rw [(Finset.mem_filter.mp hw).2, ← (Finset.mem_filter.mp hw₀).2, hw₀_eq]
              have hdiff_eq : lastVal (pref (k + 1) z) =
                  (z.1 - z₀.1) ⟨gk.1 + mStar, hadd_mem gk.1 gk.2 mStar hmStar_mem⟩ := by
                simp only [lastVal, ← hw₀_eq, pref, Fin.val_last, Pi.sub_apply, gk]
                split_ifs with hlt
                · rfl
                · omega
              rw [hdiff_eq, SetLike.mem_coe, mem_torusTorsionSubgroup_iff]
              have hsub_mem : z.1 - z₀.1 ∈ Zn := Zn.sub_mem z.2 z₀.2
              have heq_gk := hsub_mem gk
              rw [← Finset.add_sum_erase _ _
                (Finset.mem_attach f.coeff.support ⟨mStar, hmStar_mem⟩)] at heq_gk
              have hrest_zero : ∑ m ∈ f.coeff.support.attach.erase ⟨mStar, hmStar_mem⟩,
                  f.coeff m.1 • (z.1 - z₀.1) ⟨gk.1 + m.1, hadd_mem gk.1 gk.2 m.1 m.2⟩ = 0 := by
                refine Finset.sum_eq_zero fun m hm ↦ ?_
                have hm_supp : m.1 ∈ f.coeff.support := m.2
                have hm_ne : m.1 ≠ mStar := fun h ↦
                  (Finset.mem_erase.mp hm).1 (Subtype.ext h)
                have hm_lt : toLex m.1 < toLex mStar :=
                  lt_of_le_of_ne (hmStar_max m.1 hm_supp) (fun h ↦ hm_ne (toLex.injective h))
                let hpt : Qn := ⟨gk.1 + m.1, hadd_mem gk.1 gk.2 m.1 hm_supp⟩
                have hzero_pt : (z.1 - z₀.1) hpt = 0 := by
                  by_cases hB : hpt.1 - mStar ∈ zdCube d (n - D)
                  · let g' : Qm := ⟨hpt.1 - mStar, hB⟩
                    have hg'_eq : g'.1 + mStar = hpt.1 := sub_add_cancel _ _
                    have hg'_lt : toLex g'.1 < toLex gk.1 := by
                      have hshift := toLex_shift_lt (c := g'.1) hm_lt
                      have htarget : mStar + g'.1 - m.1 = gk.1 := by
                        simp only [g', hpt]; abel
                      rwa [htarget] at hshift
                    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem (hL_mem g')
                    have hjk : j < k := by
                      by_contra hge; push Not at hge
                      rcases eq_or_lt_of_le hge with rfl | hlt
                      · exact hg'_lt.ne (congrArg (fun x : Qm ↦ toLex x.1) hj_eq.symm)
                      · have hlt' := hL_strict k j hk hj_lt hlt
                        rw [hj_eq] at hlt'
                        exact not_lt_of_gt hlt' hg'_lt
                    have hagree := congrFun hrest ⟨j, hjk⟩
                    simp only [restrict, pref, Fin.val_castSucc,
                      Nat.lt_of_lt_of_le hjk (Nat.le_of_succ_le hk), ↓reduceDIte] at hagree
                    have hsub_pt :
                        (⟨L[j].1 + mStar, hadd_mem L[j].1 L[j].2 mStar hmStar_mem⟩ : Qn) =
                        hpt := Subtype.ext (by simp only [hj_eq, hg'_eq])
                    rw [hsub_pt] at hagree
                    exact sub_eq_zero.mpr hagree
                  · have hagree := congrFun ((hS z hz).trans (hS z₀ hz₀).symm) ⟨hpt, hB⟩
                    exact sub_eq_zero.mpr hagree
                rw [hzero_pt, smul_zero]
              rw [hrest_zero, add_zero] at heq_gk
              exact heq_gk
            let _ : NeZero cStar.natAbs := ⟨Int.natAbs_ne_zero.mpr hcStar_ne⟩
            have hcard_tors : Nat.card (TorusTorsionSubgroup cStar) = cStar.natAbs := by
              rw [Nat.card_congr (torusTorsionSubgroupEquivZMod hcStar_ne).toEquiv]
              simp [Nat.card_eq_fintype_card, ZMod.card]
            let _ : Fintype (TorusTorsionSubgroup cStar) :=
              Fintype.ofEquiv (ZMod cStar.natAbs)
                (torusTorsionSubgroupEquivZMod hcStar_ne).symm.toEquiv
            have hcard_le : fib.card ≤ Fintype.card (TorusTorsionSubgroup cStar) := by
              refine Finset.card_le_card_of_injOn
                (fun w ↦ if hw : w ∈ fib then ⟨lastVal w, hmem_tors w hw⟩ else 0)
                (fun _ _ ↦ Finset.mem_univ _) ?_
              intro w₁ hw₁ w₂ hw₂ heq
              have hw₁' : w₁ ∈ fib := hw₁
              have hw₂' : w₂ ∈ fib := hw₂
              simp only [hw₁', hw₂', ↓reduceDIte] at heq
              exact hinj hw₁ hw₂ (congrArg Subtype.val heq)
            rw [← Nat.card_eq_fintype_card] at hcard_le
            exact hcard_le.trans_eq hcard_tors
          · change fib.card ≤ cStar.natAbs
            rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
            exact Nat.zero_le _
        have hpart : (S.image (pref (k + 1))).card =
            ∑ v ∈ S.image (pref k),
              ((S.image (pref (k + 1))).filter (fun w ↦ restrict w = v)).card := by
          rw [← himg_eq, Finset.card_eq_sum_card_image restrict]
        rw [hpart, pow_succ]
        exact (Finset.sum_le_sum hfiber_le).trans (by
          simpa [Finset.sum_const, smul_eq_mul] using Nat.mul_le_mul_right cStar.natAbs (ih hk'))
    have hinj_full : Set.InjOn (pref L.length) (S : Set Zn) := by
      intro z₁ hz₁ z₂ hz₂ heq
      apply Subtype.ext; ext h
      by_cases hB : h.1 - mStar ∈ zdCube d (n - D)
      · let g : Qm := ⟨h.1 - mStar, hB⟩
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem (hL_mem g)
        have h1 := congrFun heq ⟨j, hj_lt⟩
        simp only [pref, hj_lt, ↓reduceDIte] at h1
        have hpt : (⟨L[j].1 + mStar, hadd_mem L[j].1 L[j].2 mStar hmStar_mem⟩ : Qn) = h :=
          Subtype.ext (by rw [hj_eq]; exact sub_add_cancel _ _)
        rwa [hpt] at h1
      · exact congrFun ((hS z₁ hz₁).trans (hS z₂ hz₂).symm) ⟨h, hB⟩
    rw [← hL_len, ← Finset.card_image_of_injOn hinj_full]
    exact hpref_card L.length le_rfl
  -- Linear algebra: Toeplitz blocks TE, TB, S = -(TE⁻¹ * TB), G = 1 + Sᵀ * S
  let T : Matrix Qm Qn ℝ := fun g h ↦ (f.coeff (h.1 - g.1) : ℝ)
  let TE : Matrix Qm Qm ℝ := fun g g' ↦ T g (eSplit (Sum.inl g'))
  let TB : Matrix Qm Bn ℝ := fun g b ↦ T g (eSplit (Sum.inr b))
  have hTE_det : TE.det = (cStar : ℝ) ^ Fintype.card Qm := by
    let idxToQm : Fin (Fintype.card Qm) → Qm := fun i ↦ L[i.val]'(by omega)
    have hidx_inj : Function.Injective idxToQm := fun i j hij ↦ by
      have h1 : Llex[i.val]'(by omega) = Llex[j.val]'(by omega) := by
        rw [← hL_get i.val (by omega), ← hL_get j.val (by omega)]
        exact congrArg (fun g : Qm ↦ toLex g.1) hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hLlex_nodup).mp h1)
    let eLex : Fin (Fintype.card Qm) ≃ Qm :=
      Equiv.ofBijective idxToQm ((Fintype.bijective_iff_injective_and_card idxToQm).mpr
        ⟨hidx_inj, Fintype.card_fin _⟩)
    let TE' : Matrix (Fin (Fintype.card Qm)) (Fin (Fintype.card Qm)) ℝ :=
      TE.submatrix eLex eLex
    have hTE'_low : TE'.IsLowerTriangular := by
      intro i j hij
      change TE (eLex i) (eLex j) = 0
      simp only [TE, T, eSplit, Equiv.coe_fn_mk, Sum.elim_inl]
      have hgt : toLex (eLex i).1 < toLex (eLex j).1 :=
        hL_strict i.val j.val (by omega) (by omega) hij
      have hnot_mem : (eLex j).1 + mStar - (eLex i).1 ∉ f.coeff.support := by
        intro hmem
        have hle := hmStar_max _ hmem
        have hgt' : toLex mStar < toLex ((eLex j).1 + mStar - (eLex i).1) :=
          toLex_shift_lt hgt
        exact not_lt_of_ge hle hgt'
      rw [Finsupp.notMem_support_iff.mp hnot_mem, Int.cast_zero]
    have hdet' := Matrix.det_of_isLowerTriangular TE' hTE'_low
    have hdiag : ∀ i : Fin (Fintype.card Qm), TE' i i = (cStar : ℝ) := fun i ↦ by
      change TE (eLex i) (eLex i) = (cStar : ℝ)
      simp [TE, T, eSplit, cStar]
    simp_rw [hdiag, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdet'
    rw [← Matrix.det_submatrix_equiv_self eLex TE]
    exact hdet'
  have hTE_det_ne : TE.det ≠ 0 := by
    rw [hTE_det]; exact pow_ne_zero _ (Int.cast_ne_zero.mpr hcStar_ne)
  have hTE_unit : IsUnit TE.det := isUnit_iff_ne_zero.mpr hTE_det_ne
  let Smat : Matrix Qm Bn ℝ := -(TE⁻¹ * TB)
  let Gmat : Matrix Bn Bn ℝ := (1 : Matrix Bn Bn ℝ) + Smatᵀ * Smat
  have hGmat_pd : Gmat.PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_transpose_mul_self Smat)
  have hTT_eq : T * Tᵀ = TE * TEᵀ + TB * TBᵀ := by
    ext g₁ g₂
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
    rfl
  have hgram_det : Gmat.det * ((cStar.natAbs : ℝ) ^ Fintype.card Qm) ^ 2 = (T * Tᵀ).det := by
    have h := det_gram_eq_div_sq TE TB hTE_det_ne
    dsimp only at h
    rw [← hTT_eq, hTE_det] at h
    have habs : ((cStar : ℝ) ^ Fintype.card Qm) ^ 2 =
        ((cStar.natAbs : ℝ) ^ Fintype.card Qm) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm (Fintype.card Qm) 2, pow_mul, pow_mul]
      congr 1
      rcases Int.natAbs_eq cStar with hc | hc
      · rw [hc]; simp
      · rw [hc]; simp
    simpa only [Gmat, Smat, habs] using h
  have hTT_det_le : (T * Tᵀ).det * η ^ Fintype.card Bn ≤
      (circulantMat d f n * (circulantMat d f n)ᵀ +
        η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).det := by
    rw [hcard_Bn]
    exact det_toeplitz_mul_transpose_le_circulant hsupp hD hη
  -- Construct maximal (δ / 2)-separated finset S ⊆ Zn
  set eps2 : ℝ := δ / 2 with heps2_def
  have heps2_pos : 0 < eps2 := by positivity
  set r : ℝ := δ / 4 with hr_def
  have hr_pos : 0 < r := by positivity
  have hr_lt_half : r < 1 / 2 := by rw [hr_def]; linarith
  -- Packing bound for ANY eps2-separated finset S ⊆ Zn
  let J : (Bn → ℝ) → (Qn → ℝ) := fun w h ↦
    match eSplit.symm h with
    | Sum.inl g => (Smat *ᵥ w) g
    | Sum.inr b => w b
  let W : Set (Bn → ℝ) := {w | w ⬝ᵥ (Gmat *ᵥ w) < r ^ 2}
  have hW_open : IsOpen W := by
    have hcont : Continuous fun w : Bn → ℝ ↦ w ⬝ᵥ (Gmat *ᵥ w) := by
      change Continuous fun w : Bn → ℝ ↦ ∑ b : Bn, w b * ∑ b' : Bn, Gmat b b' * w b'
      fun_prop
    exact isOpen_lt hcont continuous_const
  have hJ_lt_r : ∀ w ∈ W, ∀ h : Qn, |J w h| < r := fun w hw h ↦ by
    have hw' : w ⬝ᵥ (Gmat *ᵥ w) < r ^ 2 := hw
    have hsum_eq : ∑ h' : Qn, (J w h') ^ 2 = w ⬝ᵥ (Gmat *ᵥ w) := by
      rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
      have h1 : ∑ g : Qm, (J w (eSplit (Sum.inl g))) ^ 2 = (Smat *ᵥ w) ⬝ᵥ (Smat *ᵥ w) := by
        simp only [J, Equiv.symm_apply_apply, dotProduct, sq]
      have h2 : ∑ b : Bn, (J w (eSplit (Sum.inr b))) ^ 2 = w ⬝ᵥ w := by
        simp only [J, Equiv.symm_apply_apply, dotProduct, sq]
      rw [h1, h2, add_comm]
      simp only [Gmat, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    have hsq : (J w h) ^ 2 < r ^ 2 := by
      have hle : (J w h) ^ 2 ≤ ∑ h' : Qn, (J w h') ^ 2 :=
        Finset.single_le_sum (fun h' _ ↦ sq_nonneg (J w h')) (Finset.mem_univ h)
      linarith [hw', hsum_eq]
    have hsq_rt := Real.sqrt_lt_sqrt (sq_nonneg (J w h)) hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_pos.le] at hsq_rt
  have hW_sub : W ⊆ Set.pi Set.univ fun _ : Bn ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    intro w hw b _
    have hb := hJ_lt_r w hw b.1
    have hJb : J w b.1 = w b := by
      have : eSplit.symm b.1 = Sum.inr b := eSplit.symm_apply_eq.mpr rfl
      simp [J, this]
    rw [hJb, abs_lt] at hb
    exact ⟨by linarith, by linarith⟩
  let psi : (Bn → ℝ) → Zn := fun w ↦
    ⟨fun h ↦ (J w h : UnitAddCircle), fun g ↦ by
      have hreal : ∑ m ∈ f.coeff.support.attach, (f.coeff m.1 : ℝ) *
          J w ⟨g.1 + m.1, hadd_mem g.1 g.2 m.1 m.2⟩ = 0 := by
        have hTJ : (T *ᵥ J w) g = 0 := by
          rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
          have hE : ∑ g' : Qm, T g (eSplit (Sum.inl g')) * J w (eSplit (Sum.inl g')) =
              (TE *ᵥ (Smat *ᵥ w)) g := by
            simp [TE, J, Matrix.mulVec, dotProduct]
          have hB : ∑ b : Bn, T g (eSplit (Sum.inr b)) * J w (eSplit (Sum.inr b)) =
              (TB *ᵥ w) g := by
            simp [TB, J, Matrix.mulVec, dotProduct]
          rw [hE, hB, Matrix.mulVec_mulVec]
          have hprod : TE * Smat = -TB := by
            simp [Smat, Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv TE hTE_unit]
          rw [hprod, Matrix.neg_mulVec, Pi.neg_apply, neg_add_cancel]
        have hsum_T : (T *ᵥ J w) g =
            ∑ m ∈ f.coeff.support.attach, (f.coeff m.1 : ℝ) *
              J w ⟨g.1 + m.1, hadd_mem g.1 g.2 m.1 m.2⟩ := by
          rw [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_subset (Finset.subset_univ (f.coeff.support.attach.image
            fun m ↦ (⟨g.1 + m.1, hadd_mem g.1 g.2 m.1 m.2⟩ : Qn)))]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp [T]
            · intro m₁ _ m₂ _ heq
              exact Subtype.ext (add_left_cancel (congrArg Subtype.val heq))
          · intro h _ hnot
            have hcoeff0 : f.coeff (h.1 - g.1) = 0 := by
              by_contra hne
              have hmem := Finsupp.mem_support_iff.mpr hne
              refine hnot (Finset.mem_image.mpr ⟨⟨h.1 - g.1, hmem⟩, Finset.mem_attach _ _, ?_⟩)
              exact Subtype.ext (add_sub_cancel _ _)
            simp [T, hcoeff0]
        linarith [hTJ, hsum_T]
      have hmk : ∑ m ∈ f.coeff.support.attach, f.coeff m.1 •
          (J w ⟨g.1 + m.1, hadd_mem g.1 g.2 m.1 m.2⟩ : UnitAddCircle) =
          ((∑ m ∈ f.coeff.support.attach, (f.coeff m.1 : ℝ) *
            J w ⟨g.1 + m.1, hadd_mem g.1 g.2 m.1 m.2⟩ : ℝ) : UnitAddCircle) := by
        change _ = QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) _
        rw [map_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [← zsmul_eq_mul, map_zsmul]; rfl
      rw [hmk, hreal]; rfl⟩
  have hsep_bound : ∀ S : Finset Zn,
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → eps2 ≤ dist z₁.1 z₂.1) →
      (S.card : ℝ) * ((volume : Measure (Bn → ℝ)) W).toReal ≤
        (cStar.natAbs : ℝ) ^ Fintype.card Qm := by
    intro S hS_sep
    let qB : (Bn → ℝ) → UnitAddTorus Bn := fun w b ↦ (w b : UnitAddCircle)
    let V : Set (UnitAddTorus Bn) := qB '' W
    have hV_open : IsOpen V :=
      (IsOpenQuotientMap.piMap fun _ : Bn ↦ QuotientAddGroup.isOpenQuotientMap_mk
        (N := AddSubgroup.zmultiples (1 : ℝ))).isOpenMap W hW_open
    have hV_vol : (volume : Measure (UnitAddTorus Bn)) V = (volume : Measure (Bn → ℝ)) W :=
      volume_mk_image_eq hW_open hW_sub
    -- Pointwise multiplicity bound: for every b ∈ UnitAddTorus Bn, at most |cStar|^|Qm| points
    -- s ∈ S satisfy b ∈ (phi s + ·) '' V
    have hptwise : ∀ b : UnitAddTorus Bn,
        (∑ s ∈ S, ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b) ≤
          (cStar.natAbs : ℝ) ^ Fintype.card Qm := by
      intro b
      let hit : Finset Zn := S.filter fun s ↦ b ∈ (fun x ↦ phi s + x) '' V
      have hsum_hit : (∑ s ∈ S, ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b) =
          (hit.card : ℝ) := by
        simp only [hit, Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hb : b ∈ (fun x ↦ phi s + x) '' V <;> simp [Set.indicator]
      rw [hsum_hit]
      -- For each s ∈ hit, choose w_s ∈ W with phi s + qB w_s = b, so z_s := s + psi w_s has
      -- phi z_s = b
      have hex_w : ∀ s ∈ hit, ∃ w ∈ W, phi s + qB w = b := fun s hs ↦ by
        obtain ⟨x, ⟨w, hw, rfl⟩, hxb⟩ := (Finset.mem_filter.mp hs).2
        exact ⟨w, hw, hxb⟩
      let pickZ : Zn → Zn := fun s ↦
        if hs : s ∈ hit then s + psi (Classical.choose (hex_w s hs)) else 0
      have hpick_phi : ∀ s ∈ hit, phi (pickZ s) = b := fun s hs ↦ by
        simp only [pickZ, hs, ↓reduceDIte, map_add]
        have hspec := Classical.choose_spec (hex_w s hs)
        have hpsi_phi : phi (psi (Classical.choose (hex_w s hs))) =
            qB (Classical.choose (hex_w s hs)) := by
          ext i
          simp only [phi, psi, qB, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          have : eSplit.symm i.1 = Sum.inr i := eSplit.symm_apply_eq.mpr rfl
          simp [J, this]
        rw [hpsi_phi, hspec.2]
      have hpick_inj : Set.InjOn pickZ (hit : Set Zn) := by
        intro s₁ hs₁ s₂ hs₂ heq
        by_contra hne
        have hs₁' : s₁ ∈ hit := Finset.mem_coe.mp hs₁
        have hs₂' : s₂ ∈ hit := Finset.mem_coe.mp hs₂
        have hs₁S : s₁ ∈ S := (Finset.mem_filter.mp hs₁').1
        have hs₂S : s₂ ∈ S := (Finset.mem_filter.mp hs₂').1
        have hdist := hS_sep s₁ hs₁S s₂ hs₂S hne
        have hw₁ := (Classical.choose_spec (hex_w s₁ hs₁')).1
        have hw₂ := (Classical.choose_spec (hex_w s₂ hs₂')).1
        simp only [pickZ, hs₁', hs₂', ↓reduceDIte] at heq
        have hsub : s₁.1 - s₂.1 =
            (psi (Classical.choose (hex_w s₂ hs₂'))).1 -
              (psi (Classical.choose (hex_w s₁ hs₁'))).1 := by
          have hval : s₁.1 + (psi (Classical.choose (hex_w s₁ hs₁'))).1 =
              s₂.1 + (psi (Classical.choose (hex_w s₂ hs₂'))).1 := congrArg Subtype.val heq
          rw [sub_eq_sub_iff_add_eq_add, hval, add_comm]
        have hlt_eps2 : dist s₁.1 s₂.1 < eps2 := by
          rw [dist_eq_norm, hsub]
          refine (pi_norm_lt_iff heps2_pos).mpr fun h ↦ ?_
          have h1 : ‖(psi (Classical.choose (hex_w s₂ hs₂'))).1 h‖ < r := by
            simp only [psi]
            calc ‖(J (Classical.choose (hex_w s₂ hs₂')) h : UnitAddCircle)‖
                ≤ |J (Classical.choose (hex_w s₂ hs₂')) h| := by
                  rw [UnitAddCircle.norm_eq]
                  have hlt := hJ_lt_r _ hw₂ h
                  have hround : round (J (Classical.choose (hex_w s₂ hs₂')) h) = 0 := by
                    rw [round_eq_zero_iff]; rw [abs_lt] at hlt; constructor <;> linarith
                  simp [hround]
              _ < r := hJ_lt_r _ hw₂ h
          have h2 : ‖(psi (Classical.choose (hex_w s₁ hs₁'))).1 h‖ < r := by
            simp only [psi]
            calc ‖(J (Classical.choose (hex_w s₁ hs₁')) h : UnitAddCircle)‖
                ≤ |J (Classical.choose (hex_w s₁ hs₁')) h| := by
                  rw [UnitAddCircle.norm_eq]
                  have hlt := hJ_lt_r _ hw₁ h
                  have hround : round (J (Classical.choose (hex_w s₁ hs₁')) h) = 0 := by
                    rw [round_eq_zero_iff]; rw [abs_lt] at hlt; constructor <;> linarith
                  simp [hround]
              _ < r := hJ_lt_r _ hw₁ h
          have hsub_h : ‖((psi (Classical.choose (hex_w s₂ hs₂'))).1 -
                (psi (Classical.choose (hex_w s₁ hs₁'))).1) h‖ ≤
              ‖(psi (Classical.choose (hex_w s₂ hs₂'))).1 h‖ +
                ‖(psi (Classical.choose (hex_w s₁ hs₁'))).1 h‖ := by
            rw [Pi.sub_apply]; exact norm_sub_le _ _
          have hr_sum : r + r = eps2 := by rw [hr_def, heps2_def]; ring
          linarith
        linarith
      have hcard_hit : hit.card ≤ cStar.natAbs ^ Fintype.card Qm := by
        rw [← Finset.card_image_of_injOn hpick_inj]
        exact hker_card b (hit.image pickZ) fun z hz ↦ by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
          exact hpick_phi s hs
      exact_mod_cast hcard_hit
    -- Integrate both sides over UnitAddTorus Bn
    have hint_term : ∀ s ∈ S,
        Integrable (((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ))
          (volume : Measure (UnitAddTorus Bn)) := fun s _ ↦
      (integrable_const (1 : ℝ)).indicator
        ((Homeomorph.addLeft (phi s)).isOpenMap V hV_open).measurableSet
    have hint_sum_and_eq :
        Integrable (fun b : UnitAddTorus Bn ↦
          ∑ s ∈ S, ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b)
          (volume : Measure (UnitAddTorus Bn)) ∧
        (∫ b : UnitAddTorus Bn,
          ∑ s ∈ S, ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b) =
          ∑ s ∈ S, ∫ b : UnitAddTorus Bn,
            ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b := by
      have haux : ∀ T : Finset Zn,
          (∀ s ∈ T, Integrable (((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ))
            (volume : Measure (UnitAddTorus Bn))) →
          Integrable (fun b : UnitAddTorus Bn ↦
            ∑ s ∈ T, ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b)
            (volume : Measure (UnitAddTorus Bn)) ∧
          (∫ b : UnitAddTorus Bn,
            ∑ s ∈ T, ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b) =
            ∑ s ∈ T, ∫ b : UnitAddTorus Bn,
              ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b := fun T hT ↦ by
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          have ih' := ih fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)
          have ha_int := hT a (Finset.mem_insert_self a s)
          have h1 : (fun b : UnitAddTorus Bn ↦
              ∑ x ∈ insert a s, ((fun y ↦ phi x + y) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b) =
              fun b ↦ ((fun y ↦ phi a + y) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b +
                ∑ x ∈ s, ((fun y ↦ phi x + y) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b := by
            ext b; exact Finset.sum_insert ha
          refine ⟨by rw [h1]; exact ha_int.add ih'.1, ?_⟩
          rw [h1, integral_add ha_int ih'.1, ih'.2, Finset.sum_insert ha]
      exact haux S hint_term
    have hmono := integral_mono hint_sum_and_eq.1 (integrable_const _) hptwise
    rw [hint_sum_and_eq.2] at hmono
    have heach : ∀ s ∈ S,
        ∫ b : UnitAddTorus Bn, ((fun x ↦ phi s + x) '' V).indicator (1 : UnitAddTorus Bn → ℝ) b =
          ((volume : Measure (Bn → ℝ)) W).toReal := fun s _ ↦ by
      have hopen_s : IsOpen ((fun x ↦ phi s + x) '' V) :=
        (Homeomorph.addLeft (phi s)).isOpenMap V hV_open
      rw [integral_indicator_one hopen_s.measurableSet, Measure.real]
      have hpre : (fun x ↦ phi s + x) '' V = (fun x ↦ -phi s + x) ⁻¹' V := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa [Set.mem_preimage] using hy
        · intro hx
          exact ⟨-phi s + x, hx, by simp⟩
      rw [hpre, MeasureTheory.measure_preimage_add, hV_vol]
    simp_rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul] at hmono
    have huniv : (volume : Measure (UnitAddTorus Bn)) Set.univ = 1 := by
      have hpi : (Set.univ : Set (UnitAddTorus Bn)) =
          Set.pi Set.univ fun _ : Bn ↦ (Set.univ : Set UnitAddCircle) := by ext x; simp
      rw [hpi, volume_pi_pi]; simp
    rw [integral_const, Measure.real, huniv, ENNReal.toReal_one, one_smul] at hmono
    exact hmono
  -- Deduce universal upper bound on card of any eps2-separated finset S ⊆ Zn
  have hW_vol_lb := volume_ellipsoid_ge hGmat_pd hr_pos
  have hGmat_det_pos : 0 < Gmat.det := by
    rw [hGmat_pd.isHermitian.det_eq_prod_eigenvalues]
    exact Finset.prod_pos fun i _ ↦ hGmat_pd.eigenvalues_pos i
  have hW_vol_pos : 0 < ((volume : Measure (Bn → ℝ)) W).toReal := by
    have hne_top : (volume : Measure (Bn → ℝ)) W ≠ ⊤ := by
      have := volume_mk_image_eq hW_open hW_sub
      rw [← this]; exact measure_ne_top _ _
    have hpos_rhs : 0 < (Gmat.det) ^ (-(1 / 2 : ℝ)) *
        (2 * r / Real.sqrt ((Fintype.card Bn : ℝ) + 1)) ^ Fintype.card Bn := by positivity
    exact lt_of_lt_of_le hpos_rhs
      ((ENNReal.ofReal_le_iff_le_toReal hne_top).mp hW_vol_lb)
  let Mbound : ℕ := Nat.floor
    (((cStar.natAbs : ℝ) ^ Fintype.card Qm) / ((volume : Measure (Bn → ℝ)) W).toReal)
  have hcard_le_M : ∀ S : Finset Zn,
      (∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → eps2 ≤ dist z₁.1 z₂.1) → S.card ≤ Mbound := fun S hS ↦
    Nat.le_floor ((le_div_iff₀ hW_vol_pos).mpr (hsep_bound S hS))
  -- Pick a maximum-cardinality eps2-separated finset S ⊆ Zn
  let P : ℕ → Prop := fun k ↦ ∃ S : Finset Zn, S.card = k ∧
    ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁ ≠ z₂ → eps2 ≤ dist z₁.1 z₂.1
  have hP0 : P 0 := ⟨∅, rfl, by simp⟩
  let kMax : ℕ := Nat.findGreatest P Mbound
  have hPkMax : P kMax := Nat.findGreatest_spec (Nat.zero_le Mbound) hP0
  obtain ⟨Smax, hSmax_card, hSmax_sep⟩ := hPkMax
  -- Maximality implies Smax is an eps2-net in Zn
  have hSmax_net : ∀ z : Zn, ∃ s ∈ Smax, dist z.1 s.1 < eps2 := fun z ↦ by
    by_contra hno; push Not at hno
    have hz_not : z ∉ Smax := fun hmem ↦ by
      have := hno z hmem; rw [dist_self] at this; linarith
    let S' : Finset Zn := insert z Smax
    have hS'_sep : ∀ z₁ ∈ S', ∀ z₂ ∈ S', z₁ ≠ z₂ → eps2 ≤ dist z₁.1 z₂.1 := by
      intro z₁ hz₁ z₂ hz₂ hne
      rcases Finset.mem_insert.mp hz₁ with rfl | h1 <;>
        rcases Finset.mem_insert.mp hz₂ with rfl | h2
      · exact absurd rfl hne
      · exact hno z₂ h2
      · rw [dist_comm]; exact hno z₁ h1
      · exact hSmax_sep z₁ h1 z₂ h2 hne
    have hS'_card : S'.card = kMax + 1 := by rw [Finset.card_insert_of_notMem hz_not, hSmax_card]
    have hle_M : kMax + 1 ≤ Mbound := hS'_card ▸ hcard_le_M S' hS'_sep
    have hP_succ : P (kMax + 1) := ⟨S', hS'_card, hS'_sep⟩
    have hle_kMax := Nat.le_findGreatest hle_M hP_succ
    omega
  -- Convert Smax into a δ-cover F ⊆ PrincipalSubshift d f of size ≤ Smax.card
  let proj : PrincipalSubshift d f → Zn := fun x ↦
    ⟨fun h ↦ x.1 (Multiplicative.ofAdd h.1), fun g ↦ by
      have hx := x.2 g.1
      rw [principalEval, Finsupp.sum] at hx
      rwa [Finset.sum_attach (s := f.coeff.support)
        (f := fun m ↦ f.coeff m • x.1 (Multiplicative.ofAdd (g.1 + m)))]⟩
  let hitS : Finset Zn :=
    Smax.filter fun s ↦ ∃ x : PrincipalSubshift d f, dist (proj x).1 s.1 < eps2
  let pickX : (s : Zn) → s ∈ hitS → PrincipalSubshift d f :=
    fun s hs ↦ Classical.choose (Finset.mem_filter.mp hs).2
  let F : Finset (PrincipalSubshift d f) := hitS.attach.image fun s ↦ pickX s.1 s.2
  refine ⟨F, ?_, ?_⟩
  · intro x
    obtain ⟨s, hs, hxs⟩ := hSmax_net (proj x)
    have hs_hit : s ∈ hitS := Finset.mem_filter.mpr ⟨hs, ⟨x, hxs⟩⟩
    refine ⟨pickX s hs_hit, Finset.mem_image.mpr ⟨⟨s, hs_hit⟩, Finset.mem_attach _ _, rfl⟩,
      fun g ↦ ?_⟩
    have hpick_lt : dist (proj (pickX s hs_hit)).1 s.1 < eps2 :=
      Classical.choose_spec (Finset.mem_filter.mp hs_hit).2
    have h1 : dist (x.1 (Multiplicative.ofAdd g.1)) (s.1 g) < eps2 :=
      lt_of_le_of_lt (dist_le_pi_dist (proj x).1 s.1 g) hxs
    have h2 : dist ((pickX s hs_hit).1 (Multiplicative.ofAdd g.1)) (s.1 g) < eps2 :=
      lt_of_le_of_lt (dist_le_pi_dist (proj (pickX s hs_hit)).1 s.1 g) hpick_lt
    have h2eps : eps2 + eps2 = δ := by rw [heps2_def]; ring
    linarith [dist_triangle (x.1 (Multiplicative.ofAdd g.1)) (s.1 g)
      ((pickX s hs_hit).1 (Multiplicative.ofAdd g.1)),
      dist_comm (s.1 g) ((pickX s hs_hit).1 (Multiplicative.ofAdd g.1))]
  · have hF_card_le : F.card ≤ Smax.card :=
      (Finset.card_image_le).trans (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)
    have hSmax_real : (Smax.card : ℝ) ≤
        ((cStar.natAbs : ℝ) ^ Fintype.card Qm) /
          ((Gmat.det) ^ (-(1 / 2 : ℝ)) *
            (2 * r / Real.sqrt ((Fintype.card Bn : ℝ) + 1)) ^ Fintype.card Bn) := by
      have hne_top : (volume : Measure (Bn → ℝ)) W ≠ ⊤ := by
        have := volume_mk_image_eq hW_open hW_sub; rw [← this]; exact measure_ne_top _ _
      have hlb : (Gmat.det) ^ (-(1 / 2 : ℝ)) *
          (2 * r / Real.sqrt ((Fintype.card Bn : ℝ) + 1)) ^ Fintype.card Bn ≤
          ((volume : Measure (Bn → ℝ)) W).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hW_vol_lb
      have hbd := hsep_bound Smax hSmax_sep
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)).trans hbd
    have hrhs_eq : ((cStar.natAbs : ℝ) ^ Fintype.card Qm) /
        ((Gmat.det) ^ (-(1 / 2 : ℝ)) *
          (2 * r / Real.sqrt ((Fintype.card Bn : ℝ) + 1)) ^ Fintype.card Bn) =
        Real.sqrt (T * Tᵀ).det *
          (Real.sqrt ((Fintype.card Bn : ℝ) + 1) / (δ / 2)) ^ Fintype.card Bn := by
      have hsqrt_G : Real.sqrt (T * Tᵀ).det =
          (cStar.natAbs : ℝ) ^ Fintype.card Qm * Real.sqrt Gmat.det := by
        rw [← hgram_det, Real.sqrt_mul hGmat_det_pos.le,
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (cStar.natAbs : ℝ) ^ Fintype.card Qm), mul_comm]
      have hpow_neg : (Gmat.det) ^ (-(1 / 2 : ℝ)) = (Real.sqrt Gmat.det)⁻¹ := by
        rw [Real.rpow_neg hGmat_det_pos.le, ← Real.sqrt_eq_rpow]
      have h2r : 2 * r = δ / 2 := by rw [hr_def]; ring
      rw [hsqrt_G, hpow_neg, h2r, div_pow, div_pow]
      have hsq_pos : 0 < Real.sqrt Gmat.det := Real.sqrt_pos.mpr hGmat_det_pos
      have hbn_pos : 0 < Real.sqrt ((Fintype.card Bn : ℝ) + 1) := by positivity
      field_simp [hsq_pos.ne', hδ0.ne', hbn_pos.ne']
      rw [div_pow, mul_pow]
      field_simp [hδ0.ne']
    have hTT_sqrt_le : Real.sqrt (T * Tᵀ).det ≤
        Real.sqrt ((circulantMat d f n * (circulantMat d f n)ᵀ +
          η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).det) / (Real.sqrt η) ^ Fintype.card Bn := by
      have hdet_nn : 0 ≤ (T * Tᵀ).det := (posSemidef_mul_transpose_self T).det_nonneg
      rw [le_div_iff₀ (by positivity), sqrt_pow_eq hη.le, ← Real.sqrt_mul hdet_nn]
      exact Real.sqrt_le_sqrt hTT_det_le
    have hstep1 : (F.card : ℝ) ≤
        Real.sqrt ((circulantMat d f n * (circulantMat d f n)ᵀ +
          η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).det) *
          (Real.sqrt ((n ^ d - (n - D) ^ d : ℕ) + 1) / (eps2 * Real.sqrt η)) ^
            (n ^ d - (n - D) ^ d) := by
      have h1 : (F.card : ℝ) ≤ Real.sqrt (T * Tᵀ).det *
          (Real.sqrt ((Fintype.card Bn : ℝ) + 1) / (δ / 2)) ^ Fintype.card Bn :=
        (Nat.cast_le.mpr hF_card_le).trans (by rwa [← hrhs_eq])
      have h2 : Real.sqrt (T * Tᵀ).det *
          (Real.sqrt ((Fintype.card Bn : ℝ) + 1) / (δ / 2)) ^ Fintype.card Bn ≤
          (Real.sqrt ((circulantMat d f n * (circulantMat d f n)ᵀ +
            η • (1 : Matrix (Fin d → ZMod n) _ ℝ)).det) / (Real.sqrt η) ^ Fintype.card Bn) *
          (Real.sqrt ((Fintype.card Bn : ℝ) + 1) / (δ / 2)) ^ Fintype.card Bn :=
        mul_le_mul_of_nonneg_right hTT_sqrt_le (by positivity)
      refine (h1.trans h2).trans_eq ?_
      rw [hcard_Bn, heps2_def]
      have h3 : (Real.sqrt ((n ^ d - (n - D) ^ d : ℕ) + 1) / (δ / 2 * Real.sqrt η)) ^
          (n ^ d - (n - D) ^ d) =
          (Real.sqrt ((n ^ d - (n - D) ^ d : ℕ) + 1) / (δ / 2)) ^ (n ^ d - (n - D) ^ d) /
            (Real.sqrt η) ^ (n ^ d - (n - D) ^ d) := by
        rw [← div_pow, div_div]
      rw [h3]; ring
    exact hstep1

end FiniteBoxPacking

/-! ### Section 2: Main Upper Entropy Bound -/

section EntropyUpperBound

/-- **Lind–Schmidt–Ward upper entropy bound**: for every $d \ge 1$ and every nonzero integer Laurent
polynomial $f \in R_d$,
$$h_{\mathrm{top}}(X_f, \mathbb{Z}^d) \le \log M(f).$$ -/
theorem zdTopologicalEntropy_principalSubshift_le_log_mahlerMeasure
    {d : ℕ} (hd : 1 ≤ d) {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    zdTopologicalEntropy d (PrincipalSubshift d f) ≤
      (Real.log (LaurentPolynomialZ.mahlerMeasure f) : EReal) := by
  classical
  -- Shift f by uMonomial d k so its support is nonnegative
  obtain ⟨k, hk⟩ := exists_nonneg_shift f
  set g : LaurentPolynomialZ d := LaurentPolynomialZ.uMonomial d k * f
  have hg_ne : g ≠ 0 := by
    intro h0
    have := congrArg (LaurentPolynomialZ.uMonomial d (-k) * ·) h0
    rw [mul_zero, ← mul_assoc, LaurentPolynomialZ.uMonomial_neg_mul, one_mul] at this
    exact hf this
  have hmahler_eq : LaurentPolynomialZ.mahlerMeasure g = LaurentPolynomialZ.mahlerMeasure f :=
    LaurentPolynomialZ.mahlerMeasure_uMonomial_mul k f
  suffices hmain : zdTopologicalEntropy d (PrincipalSubshift d g) ≤
      (Real.log (LaurentPolynomialZ.mahlerMeasure g) : EReal) by
    rwa [zdTopologicalEntropy_principalSubshift_uMonomial_mul, hmahler_eq] at hmain
  -- Now prove for g with nonnegative support hk
  let D : ℕ := g.coeff.support.sup fun m ↦ Finset.univ.sup fun i : Fin d ↦ (m i).toNat
  have hD : ∀ m ∈ g.coeff.support, ∀ i : Fin d, (m i).toNat ≤ D := fun m hm i ↦
    (Finset.le_sup (f := fun j : Fin d ↦ (m j).toNat) (Finset.mem_univ i)).trans
      (Finset.le_sup (f := fun r ↦ Finset.univ.sup fun j : Fin d ↦ (r j).toNat) hm)
  refine iSup₂_le fun U hU ↦ ?_
  -- Extract finite box K and ε > 0 from the subspace product uniformity
  rw [uniformity_subtype, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  let G := Multiplicative (Fin d → ℤ)
  let V' : Set ((G → UnitAddCircle) × (G → UnitAddCircle)) :=
    (fun p : (G → UnitAddCircle) × (G → UnitAddCircle) ↦
      (ShiftSpace.ofFun p.1, ShiftSpace.ofFun p.2)) ⁻¹' V
  have hV' : V' ∈ 𝓤 (G → UnitAddCircle) := hV
  rw [Pi.uniformity, Filter.mem_iInf] at hV'
  obtain ⟨I, hIfin, W, hW, hWI⟩ := hV'
  have hW_eps : ∀ i : I, ∃ εi : ℝ, 0 < εi ∧
      {p : (G → UnitAddCircle) × (G → UnitAddCircle) | dist (p.1 i.1) (p.2 i.1) < εi} ⊆ W i :=
    fun i ↦ by
      have hWi := hW i
      rw [Filter.mem_comap] at hWi
      obtain ⟨t, ht, hsub⟩ := hWi
      rw [Metric.mem_uniformity_dist] at ht
      obtain ⟨εi, hεi, hsub'⟩ := ht
      exact ⟨εi, hεi, fun p hp ↦ hsub (hsub' hp)⟩
  let Ifin : Finset G := hIfin.toFinset
  let epsSet : Finset ℝ := insert (1 / 2 : ℝ)
    (Ifin.attach.image fun i ↦ Classical.choose (hW_eps ⟨i.1, hIfin.mem_toFinset.mp i.2⟩))
  let ε : ℝ := epsSet.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := by
    have hmem := Finset.min'_mem epsSet (Finset.insert_nonempty _ _)
    change 0 < epsSet.min' (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with hhalf | himg
    · rw [hhalf]; norm_num
    · obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp himg
      rw [← hi_eq]; exact (Classical.choose_spec (hW_eps ⟨i.1, hIfin.mem_toFinset.mp i.2⟩)).1
  have hε_lt1 : ε < 1 := by
    have hle : ε ≤ 1 / 2 := Finset.min'_le epsSet (1 / 2) (Finset.mem_insert_self _ _)
    linarith
  let R : ℕ := Ifin.sup fun γ ↦ Finset.univ.sup fun i : Fin d ↦ (Multiplicative.toAdd γ i).natAbs
  have hbox_sub : ∀ x y : PrincipalSubshift d g,
      (∀ b : Fin d → ℤ, (∀ i : Fin d, |b i| ≤ R) →
        dist (x.1 (Multiplicative.ofAdd b)) (y.1 (Multiplicative.ofAdd b)) < ε) →
      (x, y) ∈ U := fun x y hxy ↦ by
    refine hVU ?_
    change ((ShiftSpace.toFun x.1), (ShiftSpace.toFun y.1)) ∈ V'
    rw [hWI]
    refine Set.mem_iInter.mpr fun γ ↦ ?_
    have hγ_fin : γ.1 ∈ Ifin := hIfin.mem_toFinset.mpr γ.2
    have hε_le : ε ≤ Classical.choose (hW_eps γ) :=
      Finset.min'_le epsSet _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨⟨γ.1, hγ_fin⟩, Finset.mem_attach _ _, rfl⟩))
    have hsub := (Classical.choose_spec (hW_eps γ)).2
    refine hsub ?_
    change dist (x.1 γ.1) (y.1 γ.1) < Classical.choose (hW_eps γ)
    have hR_ge : ∀ i : Fin d, |(Multiplicative.toAdd γ.1) i| ≤ R := fun i ↦ by
      have h1 : (Multiplicative.toAdd γ.1 i).natAbs ≤ R :=
        (Finset.le_sup (f := fun j : Fin d ↦ (Multiplicative.toAdd γ.1 j).natAbs)
          (Finset.mem_univ i)).trans
          (Finset.le_sup (f := fun γ' ↦ Finset.univ.sup fun j : Fin d ↦
            (Multiplicative.toAdd γ' j).natAbs) hγ_fin)
      have h2 : |(Multiplicative.toAdd γ.1) i| = ((Multiplicative.toAdd γ.1 i).natAbs : ℤ) :=
        Int.abs_eq_natAbs _
      rw [h2]; exact_mod_cast h1
    simpa using lt_of_lt_of_le (hxy (Multiplicative.toAdd γ.1) hR_ge) hε_le
  -- Bound zdCoverEntropyEntourage d (PrincipalSubshift d g) U by
  -- (1/2) ∫ log(‖evalTorus g ϑ‖² + η) for every η > 0
  suffices hη_bd : ∀ η : ℝ, 0 < η →
      zdCoverEntropyEntourage d (PrincipalSubshift d g) U ≤
        (((1 / 2 : ℝ) *
          ∫ ϑ : UnitAddTorus (Fin d), Real.log (‖evalTorus g ϑ‖ ^ 2 + η) : ℝ) : EReal) by
    cases hent : zdCoverEntropyEntourage d (PrincipalSubshift d g) U with
    | bot => exact bot_le
    | top =>
      have h1 := hη_bd 1 one_pos
      rw [hent] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      refine ge_of_tendsto (tendsto_log_norm_sq_add_eta hg_ne hk) ?_
      filter_upwards [self_mem_nhdsWithin] with η hη
      have := hη_bd η hη
      rwa [hent, EReal.coe_le_coe_iff] at this
  intro η hη
  -- For n ≥ 1, let m = n + 2 * R; cover X_g on Q_m via card_finset_le_of_separated_on_box
  let H : C(UnitAddTorus (Fin d), ℝ) :=
    ⟨fun ϑ ↦ (1 / 2 : ℝ) * Real.log (‖evalTorus g ϑ‖ ^ 2 + η),
      continuous_const.mul
        (Continuous.log (((continuous_evalTorus g).norm.pow 2).add continuous_const)
          fun ϑ ↦ by positivity)⟩
  let seq : ℕ → ℝ := fun n ↦
    let m := n + 2 * R
    if hm : D < m then
      let _ : NeZero m := ⟨by omega⟩
      ((n ^ d : ℕ) : ℝ)⁻¹ *
        ((1 / 2 : ℝ) * ∑ k : Fin d → ZMod m,
            Real.log (‖evalTorus g (fun i ↦ (((k i).val : ℝ) / (m : ℝ) : UnitAddCircle))‖ ^ 2 + η) +
          ((m ^ d - (m - D) ^ d : ℕ) : ℝ) *
            Real.log (Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1) / (ε / 2 * Real.sqrt η)))
    else 0
  have hseq_tendsto : Tendsto seq atTop
      (𝓝 ((1 / 2 : ℝ) * ∫ ϑ : UnitAddTorus (Fin d), Real.log (‖evalTorus g ϑ‖ ^ 2 + η))) := by
    have hratio : Tendsto (fun n : ℕ ↦ ((n + 2 * R : ℕ) ^ d : ℝ) / ((n ^ d : ℕ) : ℝ))
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (2 * R : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h1
      have hpow := h1.pow d
      rw [one_pow] at hpow
      refine hpow.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← div_pow]
      congr 1; field_simp [hnR]
    have hriem := (tendsto_riemann_sum_torus H).comp (tendsto_add_atTop_nat (2 * R))
    have hriem_val : ∫ ϑ : UnitAddTorus (Fin d), H ϑ =
        (1 / 2 : ℝ) * ∫ ϑ : UnitAddTorus (Fin d), Real.log (‖evalTorus g ϑ‖ ^ 2 + η) := by
      simp [H, integral_const_mul]
    rw [hriem_val] at hriem
    have hbdry : Tendsto (fun n : ℕ ↦
        let m := n + 2 * R
        ((n ^ d : ℕ) : ℝ)⁻¹ * (((m ^ d - (m - D) ^ d : ℕ) : ℝ) *
          Real.log (Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1) / (ε / 2 * Real.sqrt η))))
        atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (1 : ℝ)) atTop (𝓝 0) :=
          (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
        have h2 := h1.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have hratio1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
          have h := (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at h
          refine h.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp [hnR]
        simpa using (h2.mul hratio1).congr' (by
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          simp only [Function.comp_apply, Real.rpow_one]
          field_simp [hn1.ne', Nat.cast_ne_zero.mpr (by omega : n ≠ 0)])
      -- Bound |boundary term| ≤ C₁ * (log(m^d + 1) / n) + C₂ / n → 0
      let C₀ : ℝ := |Real.log (ε / 2 * Real.sqrt η)|
      have hdom_tendsto : Tendsto (fun n : ℕ ↦
          ((2 * (d : ℝ) * (D : ℝ) * (2 : ℝ) ^ d) *
            ((d : ℝ) * (Real.log ((n + 2 * R : ℕ) + 1) / ((n + 2 * R : ℕ) : ℝ)) +
              (C₀ + Real.log 2) / ((n + 2 * R : ℕ) : ℝ))) *
            (((n + 2 * R : ℕ) : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 0) := by
        have hshift := hlog_div.comp (tendsto_add_atTop_nat (2 * R))
        have hinv : Tendsto (fun n : ℕ ↦ (C₀ + Real.log 2) / ((n + 2 * R : ℕ) : ℝ))
            atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (2 * R)))
        have hrat1 : Tendsto (fun n : ℕ ↦ (((n + 2 * R : ℕ) : ℝ) / (n : ℝ)) ^ d) atTop (𝓝 1) := by
          simpa only [div_pow, Nat.cast_pow] using hratio
        simpa using (((hshift.const_mul (d : ℝ)).add hinv).const_mul
          (2 * (d : ℝ) * (D : ℝ) * (2 : ℝ) ^ d)).mul hrat1
      refine squeeze_zero_norm' ?_ hdom_tendsto
      filter_upwards [Filter.eventually_ge_atTop (max 1 D)] with n hn
      set m : ℕ := n + 2 * R
      have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
      have hm_pos : 0 < m := by omega
      have hdiff_le : ((m ^ d - (m - D) ^ d : ℕ) : ℝ) ≤ (d : ℝ) * (D : ℝ) * (m : ℝ) ^ (d - 1) := by
        have hpow_diff : m ^ d - (m - D) ^ d ≤ d * D * m ^ (d - 1) := by
          have haux : ∀ k : ℕ, m ^ k - (m - D) ^ k ≤ k * D * m ^ (k - 1) := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ih =>
              cases k with
              | zero => simp; omega
              | succ k =>
                have h1 : m ^ (k + 2) - (m - D) ^ (k + 2) =
                    (m - (m - D)) * m ^ (k + 1) + (m - D) * (m ^ (k + 1) - (m - D) ^ (k + 1)) := by
                  have hle1 : m - D ≤ m := Nat.sub_le m D
                  have hle2 : (m - D) ^ (k + 1) ≤ m ^ (k + 1) := Nat.pow_le_pow_left hle1 _
                  zify [hle1, hle2, Nat.pow_le_pow_left hle1 (k + 2)]
                  ring
                have h2 : m - (m - D) ≤ D := by omega
                calc m ^ (k + 2) - (m - D) ^ (k + 2)
                    ≤ D * m ^ (k + 1) + m * ((k + 1) * D * m ^ k) := by
                      rw [h1]
                      exact Nat.add_le_add (Nat.mul_le_mul_right _ h2)
                        (Nat.mul_le_mul (Nat.sub_le m D) ih)
                  _ = (k + 2) * D * m ^ (k + 1) := by ring
          exact haux d
        exact_mod_cast hpow_diff
      have hlog_abs : |Real.log (Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1) /
          (ε / 2 * Real.sqrt η))| ≤
          (d : ℝ) * Real.log ((m : ℝ) + 1) + (C₀ + Real.log 2) := by
        have hge1 : (1 : ℝ) ≤ ((m ^ d - (m - D) ^ d : ℕ) : ℝ) + 1 :=
          by linarith [Nat.cast_nonneg (α := ℝ) (m ^ d - (m - D) ^ d)]
        have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1) :=
          Real.one_le_sqrt.mpr hge1
        have hsqrt_le : Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1) ≤
            ((m : ℝ) + 1) ^ d := by
          have h1 : ((m ^ d - (m - D) ^ d : ℕ) : ℝ) + 1 ≤ ((m : ℝ) + 1) ^ d := by
            have hle : m ^ d - (m - D) ^ d + 1 ≤ (m + 1) ^ d := by
              have hsub : m ^ d - (m - D) ^ d ≤ m ^ d := Nat.sub_le _ _
              have hlt : m ^ d < (m + 1) ^ d :=
                Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)
              omega
            exact_mod_cast hle
          have hsq_le : Real.sqrt (((m ^ d - (m - D) ^ d : ℕ) : ℝ) + 1) ≤
              ((m ^ d - (m - D) ^ d : ℕ) : ℝ) + 1 :=
            Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
          exact hsq_le.trans h1
        rw [Real.log_div (by positivity) (by positivity)]
        have hlog_sq_nn : 0 ≤ Real.log (Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1)) :=
          Real.log_nonneg hsqrt_ge1
        have hlog_sq_le : Real.log (Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1)) ≤
            (d : ℝ) * Real.log ((m : ℝ) + 1) := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hsqrt_le
        have hlog_den_le : |Real.log (ε / 2 * Real.sqrt η)| ≤ C₀ + Real.log 2 :=
          le_add_of_nonneg_right (Real.log_nonneg (by norm_num))
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg hlog_sq_nn]; linarith)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n ^ d : ℕ) : ℝ)⁻¹),
        abs_of_nonneg (Nat.cast_nonneg _)]
      have hm_pow : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ d / (m : ℝ) := by
        rw [eq_div_iff (Nat.cast_ne_zero.mpr hm_pos.ne'), ← pow_succ, Nat.sub_add_cancel hd]
      have hfactor : ((n ^ d : ℕ) : ℝ)⁻¹ * ((d : ℝ) * (D : ℝ) * (m : ℝ) ^ (d - 1)) =
          (d : ℝ) * (D : ℝ) * ((m : ℝ) / (n : ℝ)) ^ d * (m : ℝ)⁻¹ := by
        rw [hm_pow, Nat.cast_pow, div_pow]; field_simp [Nat.cast_ne_zero.mpr hm_pos.ne',
          Nat.cast_ne_zero.mpr (by omega : n ≠ 0)]
      have h1le : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ d := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        linarith
      calc ((n ^ d : ℕ) : ℝ)⁻¹ * (((m ^ d - (m - D) ^ d : ℕ) : ℝ) *
            |Real.log (Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1) / (ε / 2 * Real.sqrt η))|)
          ≤ ((n ^ d : ℕ) : ℝ)⁻¹ * (((d : ℝ) * (D : ℝ) * (m : ℝ) ^ (d - 1)) *
            ((d : ℝ) * Real.log ((m : ℝ) + 1) + (C₀ + Real.log 2))) := by
            gcongr
        _ = (d : ℝ) * (D : ℝ) *
            ((d : ℝ) * (Real.log ((m : ℝ) + 1) / (m : ℝ)) + (C₀ + Real.log 2) / (m : ℝ)) *
            ((m : ℝ) / (n : ℝ)) ^ d := by
            rw [← mul_assoc, hfactor]; ring
        _ ≤ (2 * (d : ℝ) * (D : ℝ) * (2 : ℝ) ^ d) *
            ((d : ℝ) * (Real.log ((m : ℝ) + 1) / (m : ℝ)) + (C₀ + Real.log 2) / (m : ℝ)) *
            ((m : ℝ) / (n : ℝ)) ^ d := by
            have hnn1 : 0 ≤ (d : ℝ) * (Real.log ((m : ℝ) + 1) / (m : ℝ)) +
                (C₀ + Real.log 2) / (m : ℝ) := by
              have : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith)
              have : 0 ≤ C₀ := abs_nonneg _
              have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              positivity
            have hnn2 : 0 ≤ ((m : ℝ) / (n : ℝ)) ^ d := by positivity
            have hcoef : (d : ℝ) * (D : ℝ) ≤ 2 * (d : ℝ) * (D : ℝ) * (2 : ℝ) ^ d := by
              have := mul_le_mul_of_nonneg_left h1le (by positivity : (0 : ℝ) ≤ (d : ℝ) * (D : ℝ))
              linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hnn1) hnn2
    have hcomb := (hratio.mul hriem).add hbdry
    rw [one_mul, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (D + 1)] with n hn
    have hDm : D < n + 2 * R := by omega
    have hm_ne : n + 2 * R ≠ 0 := by omega
    simp only [seq, hDm, ↓reduceDIte, Function.comp_apply, hm_ne, H, ContinuousMap.coe_mk]
    rw [← Finset.mul_sum, mul_add]
    congr 1
    have hnd_ne : ((n + 2 * R : ℕ) ^ d : ℝ) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr hm_ne)
    rw [Nat.cast_pow, Nat.cast_pow]
    field_simp [hnd_ne]
  -- Show (ENNReal.log (zdCoverMincard d (PrincipalSubshift d g) U n)) / n^d ≤ seq n eventually
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      (ENNReal.log (zdCoverMincard d (PrincipalSubshift d g) U n) : EReal) / ((n ^ d : ℕ) : EReal) ≤
        (seq n : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop (max 1 (D + 1))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hDm : D < n + 2 * R := by omega
    set m : ℕ := n + 2 * R
    let _ : NeZero m := ⟨by omega⟩
    obtain ⟨F, hF_cov, hF_card⟩ :=
      card_finset_le_of_separated_on_box hg_ne hk hD hDm hε_pos hε_lt1 η hη
    -- Shift F by ofAdd (-shift) to get a (U, n)-dynamical cover of PrincipalSubshift d g
    let shift : Fin d → ℤ := fun _ ↦ (R + n - 1 : ℤ)
    let F' : Finset (PrincipalSubshift d g) :=
      F.image fun y ↦ Multiplicative.ofAdd (-shift) • y
    have hF'_cov : IsZdDynCoverOf d U n Set.univ F' := fun x _ ↦ by
      let x' : PrincipalSubshift d g := Multiplicative.ofAdd shift • x
      obtain ⟨y, hyF, hxy⟩ := hF_cov x'
      refine ⟨Multiplicative.ofAdd (-shift) • y, Finset.mem_image_of_mem _ hyF, fun γ hγ ↦ ?_⟩
      refine hbox_sub _ _ fun b hb ↦ ?_
      have hcoord_mem : b - γ + shift ∈ zdCube d m := mem_zdCube.mpr fun i ↦ by
        have hγi := mem_zdCube.mp hγ i
        have hbi := abs_le.mp (hb i)
        simp only [Pi.add_apply, Pi.sub_apply, shift, m]
        omega
      have h1 : (Multiplicative.ofAdd γ • x).1 (Multiplicative.ofAdd b) =
          x'.1 (Multiplicative.ofAdd (b - γ + shift)) := by
        simp only [x', PrincipalSubshift.coe_smul, ShiftSpace.smul_apply]
        have heq : (Multiplicative.ofAdd γ)⁻¹ * Multiplicative.ofAdd b =
            (Multiplicative.ofAdd shift)⁻¹ * Multiplicative.ofAdd (b - γ + shift) := by
          rw [← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
          congr 1; ext i; simp; ring
        rw [heq]
      have h2 : (Multiplicative.ofAdd γ • (Multiplicative.ofAdd (-shift) • y)).1
            (Multiplicative.ofAdd b) =
          y.1 (Multiplicative.ofAdd (b - γ + shift)) := by
        simp only [PrincipalSubshift.coe_smul, ShiftSpace.smul_apply]
        have heq : (Multiplicative.ofAdd (-shift))⁻¹ *
              ((Multiplicative.ofAdd γ)⁻¹ * Multiplicative.ofAdd b) =
            Multiplicative.ofAdd (b - γ + shift) := by
          rw [← ofAdd_neg, ← ofAdd_neg, ← ofAdd_add, ← ofAdd_add]
          congr 1; ext i; simp; ring
        rw [heq]
      rw [h1, h2]
      exact hxy ⟨b - γ + shift, hcoord_mem⟩
    have hmin_le : zdCoverMincard d (PrincipalSubshift d g) U n ≤ (F.card : ℕ∞) :=
      (zdCoverMincard_le hF'_cov).trans (Nat.cast_le.mpr Finset.card_image_le)
    have hF_pos : 0 < F.card := by
      obtain ⟨y, hy, _⟩ := hF_cov 0
      exact Finset.card_pos.mpr ⟨y, hy⟩
    have hlog_le : ENNReal.log (zdCoverMincard d (PrincipalSubshift d g) U n) ≤
        (Real.log (F.card : ℝ) : EReal) := by
      have h1 : (zdCoverMincard d (PrincipalSubshift d g) U n : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) :=
        ENat.toENNReal_le.mpr hmin_le
      refine (ENNReal.log_le_log h1).trans_eq ?_
      rw [ENNReal.log_pos_real (Nat.cast_ne_zero.mpr hF_pos.ne') (ENNReal.natCast_ne_top _),
        ENNReal.toReal_natCast]
    have hdet_eq := det_circulant_mul_transpose_add_smul_one (n := m) g η
    have hdet_pos : 0 < (circulantMat d g m * (circulantMat d g m)ᵀ +
        η • (1 : Matrix (Fin d → ZMod m) _ ℝ)).det := by
      rw [hdet_eq]; exact Finset.prod_pos fun k _ ↦ by positivity
    have hlog_card_le : Real.log (F.card : ℝ) ≤
        (1 / 2 : ℝ) * ∑ k : Fin d → ZMod m,
          Real.log (‖evalTorus g (fun i ↦ (((k i).val : ℝ) / (m : ℝ) : UnitAddCircle))‖ ^ 2 + η) +
        ((m ^ d - (m - D) ^ d : ℕ) : ℝ) *
          Real.log (Real.sqrt ((m ^ d - (m - D) ^ d : ℕ) + 1) / (ε / 2 * Real.sqrt η)) := by
      have hlog_mono := Real.log_le_log (Nat.cast_pos.mpr hF_pos) hF_card
      rw [Real.log_mul (Real.sqrt_pos.mpr hdet_pos).ne' (by positivity),
        Real.log_sqrt hdet_pos.le, hdet_eq,
        Real.log_prod (fun k _ ↦ by positivity), Real.log_pow] at hlog_mono
      linarith
    have hnd_pos : (0 : ℝ) < (n ^ d : ℕ) := by positivity
    have hdiv_le : (ENNReal.log (zdCoverMincard d (PrincipalSubshift d g) U n) : EReal) /
        ((n ^ d : ℕ) : EReal) ≤ ((Real.log (F.card : ℝ) / (n ^ d : ℕ) : ℝ) : EReal) := by
      rw [EReal.coe_div, EReal.coe_natCast]
      exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hnd_pos.le) hlog_le
    refine hdiv_le.trans (EReal.coe_le_coe_iff.mpr ?_)
    simp only [seq, hDm, ↓reduceDIte, m]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hlog_card_le (by positivity)
  have hlim_ereal : Tendsto (fun n : ℕ ↦ (seq n : EReal)) atTop
      (𝓝 (((1 / 2 : ℝ) * ∫ ϑ : UnitAddTorus (Fin d),
        Real.log (‖evalTorus g ϑ‖ ^ 2 + η) : ℝ) : EReal)) :=
    (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hseq_tendsto
  exact (Filter.limsup_le_limsup hle_ev (by isBoundedDefault) (by isBoundedDefault)).trans_eq
    hlim_ereal.limsup_eq

end EntropyUpperBound

end PaperLib.Dynamics.TopologicalEntropy
