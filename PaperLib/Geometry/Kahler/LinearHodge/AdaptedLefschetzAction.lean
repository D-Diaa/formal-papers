module

public import PaperLib.Geometry.Kahler.LinearHodge.HermitianAdaptedBasis

import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# Conjugation and Lefschetz Action on the Adapted Hermitian Exterior Basis

Extends `HermitianAdaptedBasis` with explicit formulas for complex conjugation and Lefschetz
powers on the adapted orthonormal `(p, q)`-basis `adaptedExteriorVec` of a finite-dimensional
Kähler vector space `(V, g, ω, J)`:

1. `kahlerConj_adaptedExteriorVec`: conjugation acts on `adaptedExteriorVec K b s hs` by
   `(-1)^{(adaptedBothSet s).card}` times `adaptedExteriorVec K b (s.image adaptedSwapParity)`.
2. `lefschetzPow_adaptedExteriorVec` and `lefschetzMap_adaptedExteriorVec`: `L^r` inserts all
   `r`-element subsets `T ⊆ adaptedNoneSet s` of missing paired planes with coefficient
   `r! * (-i)^r`.

All results are proved under standard Lean axioms.

## Main declarations

- `Geometry.Kahler.LinearHodge.kahlerConj_adaptedExteriorVec`:
  sign-tracked parity-swapping formula for coefficient conjugation on `adaptedExteriorVec`.
- `Geometry.Kahler.LinearHodge.disjoint_pairedFinset_of_subset_adaptedNoneSet`:
  disjointness of omitted-plane index insertions with `s`.
- `Geometry.Kahler.LinearHodge.lefschetzPow_adaptedExteriorVec`,
  `Geometry.Kahler.LinearHodge.lefschetzMap_adaptedExteriorVec`:
  exact combinatorial formulas for `L^r` and `L_k` on `adaptedExteriorVec`.
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace RealInnerProductSpace
  TensorProduct WithLp

namespace Geometry.Kahler.LinearHodge

section ConjugationAndLefschetz

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma complexifyL2_equivTensor {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (T : E →ₗ[ℝ] F) (x : ℂ ⊗[ℝ] E) :
    T.toContinuousLinearMap.complexifyL2 (WithLp.complexificationEquivTensorLeft x) =
      WithLp.complexificationEquivTensorLeft (T.baseChange ℂ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul c v =>
    rw [WithLp.complexificationEquivTensorLeft_tmul_ofRealLI, map_smul,
      WithLp.complexificationOfRealLI_apply, ContinuousLinearMap.complexifyL2_toLp_ofReal,
      LinearMap.baseChange_tmul, WithLp.complexificationEquivTensorLeft_tmul_ofRealLI,
      WithLp.complexificationOfRealLI_apply]; rfl
  | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]

omit [FiniteDimensional ℝ V] in
private lemma tmulConj_mul_tensor (x y : ℂ ⊗[ℝ] _root_.ExteriorAlgebra ℝ V) :
    TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V) (x * y) =
      TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V) x *
        TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V) y := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    induction y using TensorProduct.inductionOn with
    | tmul d b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.tmulConj_tmul, map_mul]
    | add y₁ y₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]

omit [FiniteDimensional ℝ V] in
private lemma baseChange_kahlerConj (k : ℕ) (α : ExteriorComplexSpace V k) :
    (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
        ((⋀[ℝ]^k V).subtype.baseChange ℂ
          (WithLp.complexificationEquivTensorLeft.symm (kahlerConj V k α))) =
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
        (TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V)
          ((⋀[ℝ]^k V).subtype.baseChange ℂ (WithLp.complexificationEquivTensorLeft.symm α))) := by
  rw [kahlerConj_apply, LinearEquiv.symm_apply_apply, TauCeti.tmulConj_baseChange]

private lemma sort_split_lt {N : ℕ} (A B : Finset (Fin N)) (cut : ℕ)
    (hA : ∀ x ∈ A, x.val < cut) (hB : ∀ y ∈ B, cut ≤ y.val) :
    (A ∪ B).sort (· ≤ ·) = A.sort (· ≤ ·) ++ B.sort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
    ((A ∪ B).pairwise_sort (· ≤ ·)) ?_ ?_
  · refine List.pairwise_append.mpr ⟨A.pairwise_sort (· ≤ ·), B.pairwise_sort (· ≤ ·),
      fun x hx y hy ↦ ?_⟩
    rw [Finset.mem_sort] at hx hy
    exact Fin.mk_le_mk.mpr (by have := hA x hx; have := hB y hy; omega)
  · have hdisj : List.Disjoint (A.sort (· ≤ ·)) (B.sort (· ≤ ·)) := by
      intro x hx hy; rw [Finset.mem_sort] at hx hy
      have := hA x hx; have := hB x hy; omega
    have hnodup := (A.sort_nodup (· ≤ ·)).append (B.sort_nodup (· ≤ ·)) hdisj
    rw [List.perm_ext_iff_of_nodup ((A ∪ B).sort_nodup (· ≤ ·)) hnodup]
    intro x; simp [Finset.mem_sort]

/-- Complex conjugation acts on the adapted Hermitian exterior basis vector
`adaptedExteriorVec K b s hs` by swapping even/odd adapted indices and multiplying by
`(-1)^m`, where `m = (adaptedBothSet s).card`. -/
theorem kahlerConj_adaptedExteriorVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (s : Finset (Fin (2 * K.complexDim))) {k : ℕ} (hs : s.card = k) :
    kahlerConj V k (adaptedExteriorVec K b s hs) =
      (-1 : ℂ) ^ (adaptedBothSet s).card •
        adaptedExteriorVec K b (s.image adaptedSwapParity)
          (by rw [card_image_adaptedSwapParity, hs]) := by
  refine baseChange_exteriorComplexSpace_injective k ?_
  dsimp only
  rw [baseChange_kahlerConj, map_smul, map_smul, map_smul]
  rw [baseChange_adaptedExteriorVec]
  have hconj_list : ∀ l : List (Fin (2 * K.complexDim)),
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
          (TauCeti.tmulConj (_root_.ExteriorAlgebra ℝ V)
            ((_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm
              (l.map (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r))).prod)) =
        (l.map (fun r ↦ _root_.ExteriorAlgebra.ι ℂ
          (adaptedComplexVec K b (adaptedSwapParity r)))).prod := by
    intro l; induction l with
    | nil => simp [Algebra.TensorProduct.one_def]
    | cons r t ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, tmulConj_mul_tensor, ih]
      congr 1
      rw [_root_.ExteriorAlgebra.baseChangeEquiv_symm_ι, TauCeti.tmulConj_baseChange,
        tmulConj_adaptedComplexVec, ← _root_.ExteriorAlgebra.baseChangeEquiv_symm_ι,
        AlgEquiv.apply_symm_apply]
  rw [show (⋀[ℝ]^k V).subtype.baseChange ℂ
        (WithLp.complexificationEquivTensorLeft.symm (adaptedExteriorVec K b s hs)) =
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm (adaptedExteriorAlg K b s) by
    rw [← baseChange_adaptedExteriorVec K b s hs, AlgEquiv.symm_apply_apply]]
  rw [show adaptedExteriorAlg K b s = ((s.sort (· ≤ ·)).map
      (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r))).prod from
      adaptedExteriorAlg_def K b s, hconj_list]
  have hind : ∀ m : ℕ, m ≤ K.complexDim →
      (((s.filter (fun r ↦ r.val < 2 * m)).sort (· ≤ ·)).map
          (fun r ↦ _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b (adaptedSwapParity r)))).prod =
        (-1 : ℂ) ^ ((adaptedBothSet s).filter (fun a ↦ a.val < m)).card •
          adaptedExteriorAlg K b ((s.filter (fun r ↦ r.val < 2 * m)).image adaptedSwapParity) := by
    intro m hm
    induction m with
    | zero => simp [adaptedExteriorAlg_def]
    | succ m ih =>
      have hm' : m ≤ K.complexDim := by omega
      let sm := s.filter (fun r ↦ r.val < 2 * m)
      let sm1 := s.filter (fun r ↦ r.val < 2 * (m + 1))
      let r0 : Fin (2 * K.complexDim) := ⟨2 * m, by omega⟩
      let r1 : Fin (2 * K.complexDim) := ⟨2 * m + 1, by omega⟩
      let a : Fin K.complexDim := ⟨m, by omega⟩
      have hr0val : r0.val = 2 * m := rfl
      have hr1val : r1.val = 2 * m + 1 := rfl
      have haval : a.val = m := rfl
      have hswap0 : adaptedSwapParity r0 = r1 := adaptedSwapParity_even a
      have hswap1 : adaptedSwapParity r1 = r0 := adaptedSwapParity_odd a
      let tail : Finset (Fin (2 * K.complexDim)) :=
        (if r0 ∈ s then {r0} else ∅) ∪ (if r1 ∈ s then {r1} else ∅)
      have hsm1_eq : sm1 = sm ∪ tail := by
        ext r; simp only [sm1, sm, tail, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hrs, hrlt⟩
          by_cases hlt : r.val < 2 * m
          · exact Or.inl ⟨hrs, hlt⟩
          · right
            have hor : r = r0 ∨ r = r1 := by
              rcases (show r.val = 2 * m ∨ r.val = 2 * m + 1 by omega) with h | h
              · exact Or.inl (Fin.ext (by rw [hr0val]; exact h))
              · exact Or.inr (Fin.ext (by rw [hr1val]; exact h))
            rcases hor with rfl | rfl <;> simp [hrs]
        · rintro (⟨hrs, hlt⟩ | hr)
          · exact ⟨hrs, by omega⟩
          · rcases hr with h | h <;>
              (split_ifs at h with hs <;>
                simp only [Finset.notMem_empty, Finset.mem_singleton] at h)
            · exact ⟨h ▸ hs, by rw [h, hr0val]; omega⟩
            · exact ⟨h ▸ hs, by rw [h, hr1val]; omega⟩
      have htail_ge : ∀ y ∈ tail, 2 * m ≤ y.val := by
        intro y hy; dsimp only [tail] at hy
        rcases Finset.mem_union.mp hy with h | h <;>
          (split_ifs at h <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at h)
        · rw [h, hr0val]
        · rw [h, hr1val]; omega
      have hsort_split : sm1.sort (· ≤ ·) = sm.sort (· ≤ ·) ++ tail.sort (· ≤ ·) := by
        rw [hsm1_eq]
        exact sort_split_lt sm tail (2 * m) (fun x hx ↦ (Finset.mem_filter.mp hx).2) htail_ge
      have hsort_img : (sm1.image adaptedSwapParity).sort (· ≤ ·) =
          (sm.image adaptedSwapParity).sort (· ≤ ·) ++
            (tail.image adaptedSwapParity).sort (· ≤ ·) := by
        rw [hsm1_eq, Finset.image_union]
        refine sort_split_lt _ _ (2 * m) ?_ ?_
        · intro x hx
          obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
          have hx0 : x₀.val < 2 * m := (Finset.mem_filter.mp hx₀).2
          rw [adaptedSwapParity_val]
          by_cases hev : Even x₀.val
          · rcases hev with ⟨c, hc⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨c, hc⟩))]; omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hev h))]; omega
        · intro y hy
          obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
          have hy0 : 2 * m ≤ y₀.val := htail_ge y₀ hy₀
          rw [adaptedSwapParity_val]
          by_cases hev : Even y₀.val
          · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hev))]; omega
          · rcases Nat.even_or_odd y₀.val with hev' | ⟨c, hc⟩
            · exact False.elim (hev hev')
            · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hev h))]; omega
      dsimp only [sm] at hsort_img
      change ((sm1.sort (· ≤ ·)).map _).prod =
        (-1 : ℂ) ^ ((adaptedBothSet s).filter (fun c ↦ c.val < m + 1)).card •
          adaptedExteriorAlg K b (sm1.image adaptedSwapParity)
      rw [hsort_split, List.map_append, List.prod_append]
      change ((sm.sort (· ≤ ·)).map _).prod * ((tail.sort (· ≤ ·)).map _).prod = _
      rw [ih hm', adaptedExteriorAlg_def, adaptedExteriorAlg_def, hsort_img,
        List.map_append, List.prod_append]
      have hboth_filter : (adaptedBothSet s).filter (fun c ↦ c.val < m + 1) =
          (adaptedBothSet s).filter (fun c ↦ c.val < m) ∪
            (if a ∈ adaptedBothSet s then {a} else ∅) := by
        ext c; simp only [Finset.mem_filter, Finset.mem_union]
        by_cases ha : a ∈ adaptedBothSet s
        · simp only [ha, ↓reduceIte, Finset.mem_singleton]
          refine ⟨fun ⟨hc1, hc2⟩ ↦ ?_, ?_⟩
          · by_cases hca : c = a
            · exact Or.inr hca
            · exact Or.inl ⟨hc1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2)
                (fun hcm ↦ hca (Fin.ext (by rw [haval]; exact hcm)))⟩
          · rintro (⟨hc1, hc2⟩ | rfl)
            · exact ⟨hc1, by omega⟩
            · exact ⟨ha, by rw [haval]; omega⟩
        · simp only [ha, ↓reduceIte, Finset.notMem_empty, or_false]
          refine ⟨fun ⟨hc1, hc2⟩ ↦ ⟨hc1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2) ?_⟩,
            fun ⟨hc1, hc2⟩ ↦ ⟨hc1, by omega⟩⟩
          intro hcm
          have hca : c = a := Fin.ext (hcm.trans haval.symm)
          exact ha (hca ▸ hc1)
      have hadisj : Disjoint ((adaptedBothSet s).filter (fun c ↦ c.val < m))
          (if a ∈ adaptedBothSet s then {a} else ∅) := by
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        split_ifs at hc2 with ha
        · simp only [Finset.mem_singleton] at hc2
          subst hc2
          have hlt := (Finset.mem_filter.mp hc1).2
          rw [haval] at hlt; omega
        · simp at hc2
      rw [hboth_filter, Finset.card_union_of_disjoint hadisj]
      by_cases hr0 : r0 ∈ s <;> by_cases hr1 : r1 ∈ s
      · have ha_mem : a ∈ adaptedBothSet s := (mem_adaptedBothSet s a).mpr ⟨hr0, hr1⟩
        have htail : tail = {r0, r1} := by simp [tail, hr0, hr1]
        have htail_sort : tail.sort (· ≤ ·) = [r0, r1] := by
          refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
            (tail.pairwise_sort (· ≤ ·)) (by simp [r0, r1]) ?_
          rw [List.perm_ext_iff_of_nodup (tail.sort_nodup (· ≤ ·))
            (by simp [r0, r1, Fin.ext_iff])]
          intro x; simp [htail, Finset.mem_sort]
        have himg_eq : tail.image adaptedSwapParity = {r0, r1} := by
          ext x; simp only [htail, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨y, rfl | rfl, rfl⟩
            · right; exact hswap0
            · left; exact hswap1
          · rintro (rfl | rfl)
            · exact ⟨r1, Or.inr rfl, hswap1⟩
            · exact ⟨r0, Or.inl rfl, hswap0⟩
        have himg_sort : (tail.image adaptedSwapParity).sort (· ≤ ·) = [r0, r1] := by
          refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
            ((tail.image adaptedSwapParity).pairwise_sort (· ≤ ·)) (by simp [r0, r1]) ?_
          rw [List.perm_ext_iff_of_nodup ((tail.image adaptedSwapParity).sort_nodup (· ≤ ·))
            (by simp [r0, r1, Fin.ext_iff])]
          intro x; simp [himg_eq, Finset.mem_sort]
        rw [htail_sort, himg_sort]
        have hswap := eq_neg_of_add_eq_zero_right (_root_.ExteriorAlgebra.ι_add_mul_swap
          (R := ℂ) (adaptedComplexVec K b r0) (adaptedComplexVec K b r1))
        simp only [ha_mem, ↓reduceIte, Finset.card_singleton, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one, hswap0, hswap1, hswap, smul_mul_assoc,
          mul_neg, neg_smul, pow_add, pow_one]
      · have ha_mem : a ∉ adaptedBothSet s := fun h ↦ hr1 ((mem_adaptedBothSet s a).mp h).2
        have htail : tail = {r0} := by simp [tail, hr0, hr1]
        have himg_eq : tail.image adaptedSwapParity = {r1} := by ext x; simp [htail, hswap0]
        rw [show tail.sort (· ≤ ·) = [r0] by simp [htail],
          show (tail.image adaptedSwapParity).sort (· ≤ ·) = [r1] by simp [himg_eq]]
        simp [ha_mem, hswap0]
      · have ha_mem : a ∉ adaptedBothSet s := fun h ↦ hr0 ((mem_adaptedBothSet s a).mp h).1
        have htail : tail = {r1} := by simp [tail, hr0, hr1]
        have himg_eq : tail.image adaptedSwapParity = {r0} := by ext x; simp [htail, hswap1]
        rw [show tail.sort (· ≤ ·) = [r1] by simp [htail],
          show (tail.image adaptedSwapParity).sort (· ≤ ·) = [r0] by simp [himg_eq]]
        simp [ha_mem, hswap1]
      · have ha_mem : a ∉ adaptedBothSet s := fun h ↦ hr0 ((mem_adaptedBothSet s a).mp h).1
        simp [show tail = ∅ by simp [tail, hr0, hr1], ha_mem]
  have hs_full : s.filter (fun r ↦ r.val < 2 * K.complexDim) = s :=
    Finset.filter_true_of_mem fun r _ ↦ r.isLt
  have hboth_full :
      (adaptedBothSet s).filter (fun a ↦ a.val < K.complexDim) = adaptedBothSet s :=
    Finset.filter_true_of_mem fun a _ ↦ a.isLt
  simpa only [hs_full, hboth_full] using hind K.complexDim le_rfl

private noncomputable def etaAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val, by omega⟩) *
    _root_.ExteriorAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b ⟨2 * a.val + 1, by omega⟩)

private lemma etaAlg_mem_center (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim) :
    etaAlg K b a ∈ Subalgebra.center ℂ (_root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V)) :=
  TauCeti.ExteriorAlgebra.mem_center_of_mem_of_even
    (by rw [_root_.ExteriorAlgebra.exteriorPower, pow_two]
        exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _))
    (by decide)

private noncomputable def etaProd (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (M : Finset (Fin K.complexDim)) :
    _root_.ExteriorAlgebra ℂ (ℂ ⊗[ℝ] V) :=
  M.noncommProd (etaAlg K b)
    (fun _ _ _ _ _ ↦ (Subalgebra.mem_center_iff.mp (etaAlg_mem_center K b _)) _)

private lemma coe_kahlerBivector_pow (K : KahlerVectorSpace V) (r : ℕ) :
    (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) ^ r =
      (r.factorial : ℝ) • (kahlerPowerBivector K r : _root_.ExteriorAlgebra ℝ V) := by
  induction r with
  | zero => rw [pow_zero, Nat.factorial_zero, Nat.cast_one, one_smul, coe_kahlerPowerBivector_zero]
  | succ r ih =>
    rw [pow_succ', ih, coe_kahlerPowerBivector_succ, Algebra.mul_smul_comm, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, show ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) *
        ((r : ℝ) + 1)⁻¹ = (r.factorial : ℝ) by push_cast; field_simp]

private lemma baseChange_lefschetzMap (K : KahlerVectorSpace V) (d : ℕ)
    (β : ExteriorComplexSpace V d) :
    (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
        ((⋀[ℝ]^(d + 2) V).subtype.baseChange ℂ
          (WithLp.complexificationEquivTensorLeft.symm (lefschetzMap K d β))) =
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
          ((1 : ℂ) ⊗ₜ[ℝ] (K.kahlerBivector : _root_.ExteriorAlgebra ℝ V)) *
        (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
          ((⋀[ℝ]^d V).subtype.baseChange ℂ
            (WithLp.complexificationEquivTensorLeft.symm β)) := by
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective β
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    rw [lefschetzMap_def, complexifyL2_equivTensor, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, Submodule.coe_subtype, Submodule.coe_subtype,
      coe_realLefschetzMap_apply, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, mul_add] at h₁ h₂ ⊢; rw [h₁, h₂]

private lemma baseChange_lefschetzPow (K : KahlerVectorSpace V) (k r : ℕ)
    (α : ExteriorComplexSpace V k) :
    (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
        ((⋀[ℝ]^(k + 2 * r) V).subtype.baseChange ℂ
          (WithLp.complexificationEquivTensorLeft.symm (lefschetzPow K k r α))) =
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
          ((1 : ℂ) ⊗ₜ[ℝ] ((K.kahlerBivector : _root_.ExteriorAlgebra ℝ V) ^ r)) *
        (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
          ((⋀[ℝ]^k V).subtype.baseChange ℂ
            (WithLp.complexificationEquivTensorLeft.symm α)) := by
  induction r with
  | zero =>
    rw [lefschetzPow_zero, ContinuousLinearMap.id_apply, pow_zero]
    rw [show (1 : ℂ) ⊗ₜ[ℝ] (1 : _root_.ExteriorAlgebra ℝ V) = 1 from rfl, map_one, one_mul]
    rfl
  | succ r ih =>
    rw [lefschetzPow_succ, ContinuousLinearMap.comp_apply]
    have hstep := baseChange_lefschetzMap K (k + 2 * r) (lefschetzPow K k r α)
    change (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ)
        ((⋀[ℝ]^((k + 2 * r) + 2) V).subtype.baseChange ℂ
          (WithLp.complexificationEquivTensorLeft.symm
            (lefschetzMap K (k + 2 * r) (lefschetzPow K k r α)))) = _
    rw [hstep, ih, ← mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ']

private lemma etaAlg_mul_adaptedExteriorAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) (a : Fin K.complexDim)
    (s : Finset (Fin (2 * K.complexDim))) :
    etaAlg K b a * adaptedExteriorAlg K b s =
      if a ∈ adaptedNoneSet s then
        (-Complex.I) • adaptedExteriorAlg K b
          (insert ⟨2 * a.val, by omega⟩ (insert ⟨2 * a.val + 1, by omega⟩ s))
      else 0 := by
  let r0 : Fin (2 * K.complexDim) := ⟨2 * a.val, by omega⟩
  let r1 : Fin (2 * K.complexDim) := ⟨2 * a.val + 1, by omega⟩
  have hr0val : r0.val = 2 * a.val := rfl
  have hr1val : r1.val = 2 * a.val + 1 := rfl
  have heta : etaAlg K b a = (-Complex.I) •
      (_root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r0) *
        _root_.ExteriorAlgebra.ι ℂ (adaptedComplexVec K b r1)) := by
    rw [ι_adaptedComplexVec_even_mul_odd_eq K b a]
    dsimp only [etaAlg]; rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [heta, smul_mul_assoc, mul_assoc]
  by_cases ha : a ∈ adaptedNoneSet s
  · have hna := (mem_adaptedNoneSet s a).mp ha
    have hr0 : r0 ∉ s := hna.1
    have hr1 : r1 ∉ s := hna.2
    have hr0' : r0 ∉ insert r1 s := fun h ↦ by
      rcases Finset.mem_insert.mp h with h01 | h0s
      · have := congrArg Fin.val h01; rw [hr0val, hr1val] at this; omega
      · exact hr0 h0s
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha)),
      ι_adaptedComplexVec_mul_adaptedExteriorAlg_notMem K b r1 s hr1, mul_smul_comm,
      ι_adaptedComplexVec_mul_adaptedExteriorAlg_notMem K b r0 (insert r1 s) hr0']
    have hfilt : (insert r1 s).filter (· < r0) = s.filter (· < r1) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy1 | hys, hy0⟩
        · subst hy1
          have hlt := Fin.lt_def.mp hy0
          rw [hr1val, hr0val] at hlt
          omega
        · refine ⟨hys, Fin.lt_def.mpr ?_⟩
          have hlt := Fin.lt_def.mp hy0
          rw [hr0val] at hlt
          rw [hr1val]; omega
      · rintro ⟨hys, hy1⟩
        refine ⟨Or.inr hys, Fin.lt_def.mpr ?_⟩
        have hyne : y.val ≠ 2 * a.val := fun heq ↦
          hr0 (by rwa [show r0 = y from Fin.ext (hr0val.trans heq.symm)])
        have hy1' : y.val < 2 * a.val + 1 := hr1val ▸ Fin.lt_def.mp hy1
        rw [hr0val]; omega
    rw [hfilt, smul_smul, smul_smul, mul_assoc (-Complex.I), ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow, mul_one]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (ha h))]
    by_cases hr1 : r1 ∈ s
    · rw [ι_adaptedComplexVec_mul_adaptedExteriorAlg_mem K b r1 s hr1, mul_zero, smul_zero]
    · have hr0 : r0 ∈ s := by
        by_contra h0; exact ha ((mem_adaptedNoneSet s a).mpr ⟨h0, hr1⟩)
      rw [ι_adaptedComplexVec_mul_adaptedExteriorAlg_notMem K b r1 s hr1, mul_smul_comm,
        ι_adaptedComplexVec_mul_adaptedExteriorAlg_mem K b r0 _ (Finset.mem_insert_of_mem hr0),
        smul_zero, smul_zero]

private lemma etaProd_mul_adaptedExteriorAlg (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (T : Finset (Fin K.complexDim)) (s : Finset (Fin (2 * K.complexDim))) :
    etaProd K b T * adaptedExteriorAlg K b s =
      if T ⊆ adaptedNoneSet s then
        (-Complex.I) ^ T.card • adaptedExteriorAlg K b (s ∪ pairedFinset T)
      else 0 := by
  induction T using Finset.induction_on with
  | empty =>
    dsimp only [etaProd]
    erw [Finset.noncommProd_empty]
    rw [one_mul, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.empty_subset _))),
      Finset.card_empty, pow_zero, one_smul, pairedFinset_def, Finset.biUnion_empty,
      Finset.union_empty]
  | insert a T ha ih =>
    have hcomm : (↑(insert a T) : Set (Fin K.complexDim)).Pairwise
        (Function.onFun Commute (etaAlg K b)) := fun _ _ _ _ _ ↦
      (Subalgebra.mem_center_iff.mp (etaAlg_mem_center K b _)) _
    have heq : etaProd K b (insert a T) = etaAlg K b a * etaProd K b T :=
      Finset.noncommProd_insert_of_notMem T a (etaAlg K b) hcomm ha
    rw [heq, mul_assoc, ih]
    have hpair : s ∪ pairedFinset (insert a T) = insert ⟨2 * a.val, by omega⟩
        (insert ⟨2 * a.val + 1, by omega⟩ (s ∪ pairedFinset T)) := by
      rw [pairedFinset_def, Finset.biUnion_insert, ← pairedFinset_def]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    by_cases hT : T ⊆ adaptedNoneSet s
    · simp only [hT, ↓reduceIte, mul_smul_comm]
      by_cases ha_mem : a ∈ adaptedNoneSet s
      · have hsub : insert a T ⊆ adaptedNoneSet s := Finset.insert_subset_iff.mpr ⟨ha_mem, hT⟩
        have ha_none : a ∈ adaptedNoneSet (s ∪ pairedFinset T) := by
          rw [mem_adaptedNoneSet]
          have h01 := (mem_adaptedNoneSet s a).mp ha_mem
          simp only [Finset.mem_union, pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, not_or, not_exists, not_and]
          refine ⟨⟨h01.1, fun c hc ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩,
              ⟨h01.2, fun c hc ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩⟩
          · have hca : c = a := Fin.ext (by omega); exact ha (hca ▸ hc)
          · omega
          · omega
          · have hca : c = a := Fin.ext (by omega); exact ha (hca ▸ hc)
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hsub)),
          etaAlg_mul_adaptedExteriorAlg K b a _,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h ha_none)), smul_smul, ← hpair,
          Finset.card_insert_of_notMem ha, pow_succ', mul_comm ((-Complex.I) ^ T.card)]
      · have hsub : ¬ insert a T ⊆ adaptedNoneSet s := fun h ↦
          ha_mem ((Finset.insert_subset_iff.mp h).1)
        have ha_not : a ∉ adaptedNoneSet (s ∪ pairedFinset T) := fun h ↦ by
          have h' := (mem_adaptedNoneSet _ a).mp h
          exact ha_mem ((mem_adaptedNoneSet s a).mpr ⟨fun h0 ↦ h'.1 (Finset.mem_union_left _ h0),
            fun h1 ↦ h'.2 (Finset.mem_union_left _ h1)⟩)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsub h)),
          etaAlg_mul_adaptedExteriorAlg K b a _,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (ha_not h)), smul_zero]
    · have hsub : ¬ insert a T ⊆ adaptedNoneSet s := fun h ↦
        hT ((Finset.insert_subset_iff.mp h).2)
      simp [hT, hsub]

/-- Any `T ⊆ adaptedNoneSet s` induces a `pairedFinset T` disjoint from `s`. -/
theorem disjoint_pairedFinset_of_subset_adaptedNoneSet {n : ℕ}
    {s : Finset (Fin (2 * n))} {T : Finset (Fin n)} (hT : T ⊆ adaptedNoneSet s) :
    Disjoint s (pairedFinset T) := by
  rw [Finset.disjoint_left]
  intro r hrs hrT
  rw [pairedFinset_def, Finset.mem_biUnion] at hrT
  obtain ⟨a, haT, har⟩ := hrT
  have hna := (mem_adaptedNoneSet s a).mp (hT haT)
  rcases Finset.mem_insert.mp har with rfl | h1
  · exact hna.1 hrs
  · rw [Finset.mem_singleton] at h1; subst h1; exact hna.2 hrs

/-- Action of `lefschetzPow K k r` on the adapted Hermitian exterior basis vector
`adaptedExteriorVec K b s hs`. -/
theorem lefschetzPow_adaptedExteriorVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩))
    {k : ℕ} (r : ℕ) (s : Finset (Fin (2 * K.complexDim))) (hs : s.card = k) :
    lefschetzPow K k r (adaptedExteriorVec K b s hs) =
      ((r.factorial : ℂ) * (-Complex.I) ^ r) •
        ∑ T : (adaptedNoneSet s).powersetCard r,
          adaptedExteriorVec K b (s ∪ pairedFinset T.1) (by
            have hT := Finset.mem_powersetCard.mp T.2
            rw [Finset.card_union_of_disjoint (disjoint_pairedFinset_of_subset_adaptedNoneSet hT.1),
              hs, card_pairedFinset, hT.2]) := by
  refine baseChange_exteriorComplexSpace_injective (k + 2 * r) ?_
  dsimp only
  rw [baseChange_lefschetzPow, baseChange_adaptedExteriorVec, map_smul, map_smul, map_smul,
    map_sum, map_sum, map_sum]
  simp_rw [baseChange_adaptedExteriorVec]
  have hsmul_t : ∀ (c : ℝ) (z : _root_.ExteriorAlgebra ℝ V),
      (1 : ℂ) ⊗ₜ[ℝ] (c • z) = (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] z) := fun c z ↦ by
    rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one]
    symm
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [coe_kahlerBivector_pow, hsmul_t, map_smul,
    coe_kahlerPowerBivector_eq_sum_noncommProd K r b hb,
    TensorProduct.tmul_sum, map_sum, smul_mul_assoc, Finset.sum_mul]
  have hmap_term : ∀ S : Finset (Fin K.complexDim),
      (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ) ((1 : ℂ) ⊗ₜ[ℝ] S.noncommProd
        (fun a ↦ (exteriorPower.ιMulti ℝ 2
          ![b ⟨2 * a.val, by omega⟩, b ⟨2 * a.val + 1, by omega⟩] : _root_.ExteriorAlgebra ℝ V))
        (fun _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _)) = etaProd K b S := by
    intro S; induction S using Finset.induction_on with
    | empty =>
      dsimp only [etaProd]
      erw [Finset.noncommProd_empty]
      change (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ) 1 = 1
      rw [map_one]
    | insert a S ha ih =>
      have hcommR : (↑(insert a S) : Set (Fin K.complexDim)).Pairwise
          (Function.onFun Commute fun c ↦ (exteriorPower.ιMulti ℝ 2
            ![b ⟨2 * c.val, by omega⟩, b ⟨2 * c.val + 1, by omega⟩] :
              _root_.ExteriorAlgebra ℝ V)) := fun _ _ _ _ _ ↦ commute_ιMulti_two _ _ _ _
      have hcommC : (↑(insert a S) : Set (Fin K.complexDim)).Pairwise
          (Function.onFun Commute (etaAlg K b)) := fun _ _ _ _ _ ↦
        (Subalgebra.mem_center_iff.mp (etaAlg_mem_center K b _)) _
      rw [Finset.noncommProd_insert_of_notMem S a _ hcommR ha,
        ← one_mul (1 : ℂ), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul,
        show (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ) ((1 : ℂ) ⊗ₜ[ℝ]
          (exteriorPower.ιMulti ℝ 2
            ![b ⟨2 * a.val, by omega⟩, b ⟨2 * a.val + 1, by omega⟩] :
              _root_.ExteriorAlgebra ℝ V)) = etaAlg K b a by
          apply (_root_.ExteriorAlgebra.baseChangeEquiv ℝ V ℂ).symm.injective
          rw [AlgEquiv.symm_apply_apply]
          dsimp only [etaAlg]
          rw [map_mul, _root_.ExteriorAlgebra.baseChangeEquiv_symm_ι,
            _root_.ExteriorAlgebra.baseChangeEquiv_symm_ι, LinearMap.baseChange_tmul,
            LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            exteriorPower.ιMulti_apply_coe, _root_.ExteriorAlgebra.ιMulti_succ_apply,
            _root_.ExteriorAlgebra.ιMulti_succ_apply, _root_.ExteriorAlgebra.ιMulti_zero_apply,
            mul_one]; rfl,
        ih]
      dsimp only [etaProd]
      rw [Finset.noncommProd_insert_of_notMem S a (etaAlg K b) hcommC ha]
  simp_rw [hmap_term, etaProd_mul_adaptedExteriorAlg]
  rw [← Finset.sum_filter (p := fun T ↦ T ⊆ adaptedNoneSet s),
    show ((Finset.univ : Finset (Fin K.complexDim)).powersetCard r).filter
        (· ⊆ adaptedNoneSet s) = (adaptedNoneSet s).powersetCard r by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      tauto]
  rw [← Finset.sum_coe_sort ((adaptedNoneSet s).powersetCard r)]
  have hcard_eq : ∀ T : (adaptedNoneSet s).powersetCard r,
      (-Complex.I) ^ T.1.card = (-Complex.I) ^ r := fun T ↦ by
    rw [(Finset.mem_powersetCard.mp T.2).2]
  simp_rw [hcard_eq, ← Finset.smul_sum, smul_smul]
  rfl

/-- Action of `lefschetzMap K k` on the adapted Hermitian exterior basis vector
`adaptedExteriorVec K b s hs`. -/
theorem lefschetzMap_adaptedExteriorVec (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩))
    {k : ℕ} (s : Finset (Fin (2 * K.complexDim))) (hs : s.card = k) :
    lefschetzMap K k (adaptedExteriorVec K b s hs) =
      (-Complex.I) • ∑ a : (adaptedNoneSet s),
        adaptedExteriorVec K b
          (insert ⟨2 * a.1.val, by omega⟩ (insert ⟨2 * a.1.val + 1, by omega⟩ s)) (by
            have hna := (mem_adaptedNoneSet s a.1).mp a.2
            have hr0 : (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim)) ∉ s := hna.1
            have hr1 : (⟨2 * a.1.val + 1, by omega⟩ : Fin (2 * K.complexDim)) ∉ s := hna.2
            have hne : (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim)) ≠
                ⟨2 * a.1.val + 1, by omega⟩ := by simp [Fin.ext_iff]
            rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hne, hr0]),
              Finset.card_insert_of_notMem hr1, hs]) := by
  have h1 := lefschetzPow_adaptedExteriorVec K b hb 1 s hs
  rw [lefschetzPow_one] at h1
  rw [h1, Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
  congr 1
  let g : Finset (Fin K.complexDim) → ExteriorComplexSpace V (k + 2) := fun T ↦
    if hT : (s ∪ pairedFinset T).card = k + 2 then
      adaptedExteriorVec K b (s ∪ pairedFinset T) hT
    else 0
  have hLHS : (∑ T : (adaptedNoneSet s).powersetCard 1,
      adaptedExteriorVec K b (s ∪ pairedFinset T.1) (by
        have hT := Finset.mem_powersetCard.mp T.2
        rw [Finset.card_union_of_disjoint (disjoint_pairedFinset_of_subset_adaptedNoneSet hT.1),
          hs, card_pairedFinset, hT.2])) =
      ∑ T ∈ (adaptedNoneSet s).powersetCard 1, g T := by
    rw [← Finset.sum_coe_sort ((adaptedNoneSet s).powersetCard 1)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    dsimp only [g]
    have hT := Finset.mem_powersetCard.mp T.2
    have hc : (s ∪ pairedFinset T.1).card = k + 2 := by
      rw [Finset.card_union_of_disjoint (disjoint_pairedFinset_of_subset_adaptedNoneSet hT.1),
        hs, card_pairedFinset, hT.2]
    split_ifs
    rfl
  have hRHS : (∑ a : adaptedNoneSet s, adaptedExteriorVec K b
      (insert ⟨2 * a.1.val, by omega⟩ (insert ⟨2 * a.1.val + 1, by omega⟩ s)) (by
        have hna := (mem_adaptedNoneSet s a.1).mp a.2
        have hne : (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim)) ≠
            ⟨2 * a.1.val + 1, by omega⟩ := by simp [Fin.ext_iff]
        rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hne, hna.1]),
          Finset.card_insert_of_notMem hna.2, hs])) =
      ∑ a ∈ adaptedNoneSet s, g {a} := by
    rw [← Finset.sum_coe_sort (adaptedNoneSet s)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hset : insert (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim))
        (insert ⟨2 * a.1.val + 1, by omega⟩ s) = s ∪ pairedFinset {a.1} := by
      ext x; simp [pairedFinset_def]
    have hna := (mem_adaptedNoneSet s a.1).mp a.2
    have hne : (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim)) ≠
        ⟨2 * a.1.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    have hc : (s ∪ pairedFinset {a.1}).card = k + 2 := by
      rw [← hset, Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hne, hna.1]),
        Finset.card_insert_of_notMem hna.2, hs]
    dsimp only [g]
    split_ifs
    congr 1
  rw [hLHS, hRHS, Finset.powersetCard_one, Finset.sum_map]
  rfl

end ConjugationAndLefschetz

end Geometry.Kahler.LinearHodge
