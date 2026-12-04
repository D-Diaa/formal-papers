module

public import PaperLib.Analysis.PolyaSchur.WronskianSign

import PaperLib.Analysis.Complex.HalfPlaneStability.Preservers
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Topology.Algebra.Polynomial

/-!
# Finite-Degree Approximate Symbols of Hyperbolicity Preservers

This module proves the finite-degree algebraic symbol stability step of Borcea–Brändén's
univariate characterization theorem (Borcea–Brändén 2009, Theorems 2 and 5):

* For every hyperbolicity preserver `T : ℝ[X] →ₗ[ℝ] ℝ[X]` admitting three `ℝ`-linearly
  independent images of degree at most `n` (`2 ≤ n`), either the rescaled degree-`n` symbol
  polynomial `approxSymbolPoly T n = T_z((1 - z w / n)^n)` or its reflected companion
  `approxSymbolPoly (T.comp compNegX) n = T_z((1 + z w / n)^n)` belongs to
  `IsRealStableBivariate`.
* Consequently, whenever `¬ IsRankAtMostTwoInterlacingOp T`, `T ≠ 0` and there exists a strictly
  increasing sequence `φ : ℕ → ℕ` along which either every `approxSymbolPoly T (φ m)` is real
  stable or every `approxSymbolPoly (T.comp compNegX) (φ m)` is real stable.

## Main declarations

* `Polynomial.approxSymbolPoly`, `Polynomial.approxSymbolPoly_def`,
  `Polynomial.aeval_approxSymbolPoly`: the rescaled degree-`n` bivariate polynomial symbol
  `∑_{k=0}^n (n.choose k / n^k) (-1)^k (T (X^k))(X₀) X₁^k`.
* `Polynomial.IsHyperbolicityPreserver.isRealStableBivariate_approxSymbolPoly_or_compNegX`,
  `Polynomial.IsHyperbolicityPreserver.exists_strictMono_approxSymbolPoly_isRealStableBivariate`:
  finite-degree bivariate real stability above rank two and extraction of an infinite strictly
  increasing degree sequence with uniform sign.
-/

@[expose] public section

open Filter Metric Set
open scoped Topology Nat

namespace Polynomial

/-- The rescaled degree-`n` bivariate polynomial symbol
`P_n(z, w) = ∑_{k=0}^n (n.choose k / n^k) (-1)^k (T (X^k))(z) w^k` of `T : ℝ[X] →ₗ[ℝ] ℝ[X]`. -/
noncomputable def approxSymbolPoly (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) :
    MvPolynomial (Fin 2) ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    MvPolynomial.C (((n.choose k : ℝ) / ((n : ℝ) ^ k)) * (-1 : ℝ) ^ k) *
      aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (T (X ^ k)) *
      MvPolynomial.X (1 : Fin 2) ^ k

theorem approxSymbolPoly_def (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) :
    approxSymbolPoly T n =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.C (((n.choose k : ℝ) / ((n : ℝ) ^ k)) * (-1 : ℝ) ^ k) *
          aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (T (X ^ k)) *
          MvPolynomial.X (1 : Fin 2) ^ k :=
  rfl

/-- Complex evaluation formula for `approxSymbolPoly T n`. -/
@[simp, grind =] theorem aeval_approxSymbolPoly (T : ℝ[X] →ₗ[ℝ] ℝ[X]) (n : ℕ) (z w : ℂ) :
    MvPolynomial.aeval ![z, w] (approxSymbolPoly T n) =
      ∑ k ∈ Finset.range (n + 1),
        (((n.choose k : ℂ) / ((n : ℂ) ^ k)) * (-1 : ℂ) ^ k) *
          aeval z (T (X ^ k)) * w ^ k := by
  rw [approxSymbolPoly_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have haeval :
      MvPolynomial.aeval ![z, w]
        (aeval (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) (T (X ^ k))) =
        aeval z (T (X ^ k)) := by
    induction (T (X ^ k)) using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | monomial m a => simp
  simp [haeval]

private noncomputable def multiAffinePoly (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ) (r : ℝ[X]) :
    MvPolynomial (Fin (k + 1)) ℝ :=
  ∑ I : Finset (Fin k),
    aeval (MvPolynomial.X (0 : Fin (k + 1)) : MvPolynomial (Fin (k + 1)) ℝ)
      (S (X ^ (k - I.card) * r)) * ∏ j ∈ I, MvPolynomial.X j.succ

private lemma multiAffinePoly_add (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ) (r₁ r₂ : ℝ[X]) :
    multiAffinePoly S k (r₁ + r₂) = multiAffinePoly S k r₁ + multiAffinePoly S k r₂ := by
  simp only [multiAffinePoly, mul_add, map_add, add_mul, Finset.sum_add_distrib]

private lemma multiAffinePoly_smul (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ) (c : ℝ) (r : ℝ[X]) :
    multiAffinePoly S k (c • r) = c • multiAffinePoly S k r := by
  simp only [multiAffinePoly, mul_smul_comm, map_smul, smul_mul_assoc, Finset.smul_sum]

private lemma multiAffinePoly_succ_decomp (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ) (r : ℝ[X]) :
    multiAffinePoly S (k + 1) r =
      MvPolynomial.rename Fin.castSucc (multiAffinePoly S k (X * r)) +
        MvPolynomial.X (Fin.last (k + 1)) *
          MvPolynomial.rename Fin.castSucc (multiAffinePoly S k r) := by
  have hren_aeval : ∀ p : ℝ[X],
      MvPolynomial.rename (Fin.castSucc : Fin (k + 1) → Fin (k + 2))
        (aeval (MvPolynomial.X (0 : Fin (k + 1)) : MvPolynomial (Fin (k + 1)) ℝ) p) =
        aeval (MvPolynomial.X (0 : Fin (k + 2)) : MvPolynomial (Fin (k + 2)) ℝ) p := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
    | monomial m a => simp
  have hpart : (Finset.univ : Finset (Finset (Fin (k + 1)))) =
      (Finset.univ.filter fun I : Finset (Fin (k + 1)) ↦ Fin.last k ∉ I) ∪
        (Finset.univ.filter fun I : Finset (Fin (k + 1)) ↦ Fin.last k ∈ I) := by
    ext I
    by_cases h : Fin.last k ∈ I <;> simp [h]
  have hdisj : Disjoint
      (Finset.univ.filter fun I : Finset (Fin (k + 1)) ↦ Fin.last k ∉ I)
      (Finset.univ.filter fun I : Finset (Fin (k + 1)) ↦ Fin.last k ∈ I) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  rw [multiAffinePoly, hpart, Finset.sum_union hdisj]
  let emb : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  congr 1
  · symm
    rw [multiAffinePoly, map_sum]
    refine Finset.sum_bij (fun I₀ _ ↦ I₀.map emb)
      (fun I₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ by
        rcases Finset.mem_map.mp h with ⟨j, -, hj⟩
        exact (Fin.castSucc_lt_last j).ne hj⟩)
      (fun I₁ _ I₂ _ h ↦ Finset.map_inj.mp h)
      (fun I hI ↦ ⟨I.preimage Fin.castSucc (Fin.castSucc_injective k).injOn, Finset.mem_univ _, by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, emb, Function.Embedding.coeFn_mk]
        refine ⟨?_, fun hx ↦ ?_⟩
        · rintro ⟨j, hj, rfl⟩; exact hj
        · have hx_ne : x ≠ Fin.last k := fun hxeq ↦
            (Finset.mem_filter.mp hI).2 (hxeq ▸ hx)
          obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hx_ne
          exact ⟨j, hx, rfl⟩⟩)
      fun I₀ _ ↦ ?_
    have hcard : k + 1 - (I₀.map emb).card = k - I₀.card + 1 := by
      rw [Finset.card_map]
      have hle : I₀.card ≤ k := (Finset.card_le_univ I₀).trans (by simp)
      omega
    rw [hcard, pow_succ, mul_assoc, map_mul, hren_aeval, map_prod, Finset.prod_map]
    simp [emb]
  · symm
    rw [multiAffinePoly, map_sum, Finset.mul_sum]
    refine Finset.sum_bij (fun I₀ _ ↦ insert (Fin.last k) (I₀.map emb))
      (fun I₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _⟩)
      (fun I₁ _ I₂ _ h ↦ by
        have hnot1 : Fin.last k ∉ I₁.map emb := fun hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨j, -, hj⟩
          exact (Fin.castSucc_lt_last j).ne hj
        have hnot2 : Fin.last k ∉ I₂.map emb := fun hm ↦ by
          rcases Finset.mem_map.mp hm with ⟨j, -, hj⟩
          exact (Fin.castSucc_lt_last j).ne hj
        have heq : (insert (Fin.last k) (I₁.map emb)).erase (Fin.last k) =
            (insert (Fin.last k) (I₂.map emb)).erase (Fin.last k) := by rw [h]
        rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at heq
        exact Finset.map_inj.mp heq)
      (fun I hI ↦ ⟨(I.erase (Fin.last k)).preimage Fin.castSucc (Fin.castSucc_injective k).injOn,
          Finset.mem_univ _, by
        ext x
        simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage, Finset.mem_erase,
          emb, Function.Embedding.coeFn_mk]
        by_cases hx : x = Fin.last k
        · subst hx; simp [(Finset.mem_filter.mp hI).2]
        · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hx
          simp [(Fin.castSucc_lt_last j).ne]⟩)
      fun I₀ _ ↦ ?_
    have hnot : Fin.last k ∉ I₀.map emb := fun hm ↦ by
      rcases Finset.mem_map.mp hm with ⟨j, -, hj⟩
      exact (Fin.castSucc_lt_last j).ne hj
    have hcard : k + 1 - (insert (Fin.last k) (I₀.map emb)).card = k - I₀.card := by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_map]; omega
    rw [hcard, Finset.prod_insert hnot, Finset.prod_map, map_mul, hren_aeval, map_prod]
    simp only [emb, Function.Embedding.coeFn_mk, MvPolynomial.rename_X, Fin.castSucc_succ,
      Fin.succ_last]
    ring

private lemma totalDegree_finsetSum_le {ι σ R : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma natDegree_prodLinear {m : ℕ} (t : Fin m → ℝ) :
    (prodLinear t).natDegree = m :=
  natDegree_eq_of_degree_eq_some (degree_prodLinear t)

private noncomputable def basisMultiAffine (S : ℝ[X] →ₗ[ℝ] ℝ[X]) (k : ℕ)
    (I : Finset (Fin k)) (j : ℕ) : MvPolynomial (Fin (k + 1)) ℂ :=
  MvPolynomial.map (algebraMap ℝ ℂ)
    (aeval (MvPolynomial.X (0 : Fin (k + 1)) : MvPolynomial (Fin (k + 1)) ℝ) (S (X ^ j)) *
      ∏ i ∈ I, MvPolynomial.X i.succ)

private lemma multiAffinePoly_totalDegree_and_tendsto (S : ℝ[X] →ₗ[ℝ] ℝ[X]) {n k : ℕ}
    (hkn : k ≤ n) {xSeq : ℕ → Fin (n - k) → ℝ} {x : Fin (n - k) → ℝ}
    (hx : Tendsto xSeq atTop (𝓝 x)) :
    ∃ D : ℕ,
      (∀ m, (MvPolynomial.map (algebraMap ℝ ℂ)
        (multiAffinePoly S k (prodLinear (xSeq m)))).totalDegree ≤ D) ∧
      (∀ μ : Fin (k + 1) →₀ ℕ,
        Tendsto (fun m ↦ (MvPolynomial.map (algebraMap ℝ ℂ)
            (multiAffinePoly S k (prodLinear (xSeq m)))).coeff μ)
          atTop
          (𝓝 ((MvPolynomial.map (algebraMap ℝ ℂ)
            (multiAffinePoly S k (prodLinear x))).coeff μ))) := by
  have hexpand : ∀ y : Fin (n - k) → ℝ,
      MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S k (prodLinear y)) =
        ∑ I : Finset (Fin k), ∑ j ∈ Finset.range (n + 1),
          MvPolynomial.C (((X ^ (k - I.card) * prodLinear y).coeff j : ℝ) : ℂ) *
            basisMultiAffine S k I j := by
    intro y
    rw [multiAffinePoly, map_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    set q : ℝ[X] := X ^ (k - I.card) * prodLinear y
    have hq_deg : q.natDegree ≤ n := by
      calc
        q.natDegree ≤ (X ^ (k - I.card) : ℝ[X]).natDegree + (prodLinear y).natDegree :=
          natDegree_mul_le
        _ = (k - I.card) + (n - k) := by rw [natDegree_X_pow, natDegree_prodLinear]
        _ ≤ n := by omega
    have hq_sum : q = ∑ j ∈ Finset.range (n + 1), q.coeff j • X ^ j := by
      ext r
      rw [finsetSum_coeff]
      by_cases hrn : r ≤ n
      · rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr; simp [Ne.symm hjr]
        · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), eq_comm]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hjn := Finset.mem_range.mp hj
        simp [show r ≠ j by omega]
    conv_lhs => rw [hq_sum]
    rw [map_sum, map_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [basisMultiAffine, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
      Complex.coe_algebraMap]
    ring
  let rowSup : Finset (Fin k) → ℕ := fun I ↦
    (Finset.range (n + 1)).sup fun j ↦ (basisMultiAffine S k I j).totalDegree
  let D : ℕ := (Finset.univ : Finset (Finset (Fin k))).sup rowSup
  refine ⟨D, fun m ↦ ?_, fun μ ↦ ?_⟩
  · rw [hexpand (xSeq m)]
    refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun I _ ↦ ?_)
    refine (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    calc
      (MvPolynomial.C (((X ^ (k - I.card) * prodLinear (xSeq m)).coeff j : ℝ) : ℂ) *
          basisMultiAffine S k I j).totalDegree ≤
          (MvPolynomial.C (((X ^ (k - I.card) * prodLinear (xSeq m)).coeff j : ℝ) :
            ℂ)).totalDegree + (basisMultiAffine S k I j).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ = (basisMultiAffine S k I j).totalDegree := by
        rw [MvPolynomial.totalDegree_C, zero_add]
      _ ≤ rowSup I :=
        Finset.le_sup (f := fun j ↦ (basisMultiAffine S k I j).totalDegree) hj
      _ ≤ D := Finset.le_sup (f := rowSup) (Finset.mem_univ I)
  · simp_rw [hexpand, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    refine tendsto_finsetSum _ fun I _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    have hcont_y : Continuous fun y : Fin (n - k) → ℝ ↦
        (((X ^ (k - I.card) * prodLinear y).coeff j : ℝ) : ℂ) := by
      let L_Ij : ℝ[X] →ₗ[ℝ] ℝ := (lcoeff ℝ j).comp (LinearMap.mulLeft ℝ (X ^ (k - I.card)))
      have heq : (fun y : Fin (n - k) → ℝ ↦
          (((X ^ (k - I.card) * prodLinear y).coeff j : ℝ) : ℂ)) =
          Complex.ofReal ∘ fun y ↦ MvPolynomial.eval y (liftProdLinear (n - k) L_Ij) := by
        ext y
        simp [L_Ij, eval_liftProdLinear]
      rw [heq]
      exact Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval _)
    exact (hcont_y.tendsto x |>.comp hx).mul_const ((basisMultiAffine S k I j).coeff μ)

private lemma isHalfPlaneStable_multiAffinePoly_of_wronskian_nonneg {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    (hS : IsHyperbolicityPreserver S) {n : ℕ} (hn : 2 ≤ n)
    {f₀ f₁ : ℝ[X]} (hf₀ : f₀.degree ≤ n) (hf₁ : f₁.degree ≤ n)
    (hli2 : LinearIndependent ℝ ![S f₀, S f₁])
    (hnonneg : ∀ t : Fin (n - 1) → ℝ, 0 ≤ MvPolynomial.eval t (wronskianMvPoly S (n - 1))) :
    (MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S n 1)).IsHalfPlaneStable := by
  have hW_ne : wronskianMvPoly S (n - 1) ≠ 0 := hS.wronskianMvPoly_ne_zero hn hf₀ hf₁ hli2
  have hind : ∀ k (hk : k ≤ n) (x : Fin (n - k) → ℝ),
      MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S k (prodLinear x)) = 0 ∨
        (MvPolynomial.map (algebraMap ℝ ℂ)
          (multiAffinePoly S k (prodLinear x))).IsHalfPlaneStable := by
    intro k
    induction k with
    | zero =>
      intro _ x
      have h0 : multiAffinePoly S 0 (prodLinear x) =
          aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) (S (prodLinear x)) := by
        simp [multiAffinePoly, Subsingleton.elim (default : Finset (Fin 0)) ∅]
      rw [h0]
      set P : ℝ[X] := S (prodLinear x)
      have hP_hyp : IsRealHyperbolic P := hS _ (isRealHyperbolic_prodLinear x)
      by_cases hP0 : P = 0
      · left; simp [hP0]
      · right
        refine MvPolynomial.isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_
        have hev : MvPolynomial.eval z
            (MvPolynomial.map (algebraMap ℝ ℂ)
              (aeval (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) P)) =
            aeval (z 0) P := by
          induction P using Polynomial.induction_on' with
          | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
          | monomial m a => simp
        rw [hev]
        exact hP_hyp.aeval_ne_zero_of_im_pos hP0 (hz 0)
    | succ k ih =>
      intro hk x
      have step_pos : ∀ x' : Fin (n - (k + 1)) → ℝ,
          (∃ y : Fin k → ℝ,
            0 < wronskianVal S (prodLinear y * prodLinear x')) →
          MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S (k + 1) (prodLinear x')) = 0 ∨
            (MvPolynomial.map (algebraMap ℝ ℂ)
              (multiAffinePoly S (k + 1) (prodLinear x'))).IsHalfPlaneStable := by
        intro x' ⟨y, hy_pos⟩
        set r : ℝ[X] := prodLinear x'
        let A : MvPolynomial (Fin (k + 1)) ℂ :=
          MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S k (X * r))
        let B : MvPolynomial (Fin (k + 1)) ℂ :=
          MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S k r)
        have hdecomp : MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S (k + 1) r) =
            MvPolynomial.rename Fin.castSucc A +
              MvPolynomial.X (Fin.last (k + 1)) * MvPolynomial.rename Fin.castSucc B := by
          rw [multiAffinePoly_succ_decomp]
          simp [A, B, MvPolynomial.map_rename]
        have hlin_st : ∀ c : ℝ, A + MvPolynomial.C (c : ℂ) * B = 0 ∨
            (A + MvPolynomial.C (c : ℂ) * B).IsHalfPlaneStable := fun c ↦ by
          let e_c : Fin (n - k) ≃ Fin ((n - (k + 1)) + 1) := finCongr (by omega)
          let xc : Fin (n - k) → ℝ := Fin.cons c x' ∘ e_c
          have hxc_prod : prodLinear xc = (X + C c) * r := by
            let g : Fin ((n - (k + 1)) + 1) → ℝ[X] := fun j ↦ X + C (Fin.cons c x' j)
            have h1 : prodLinear xc = prodLinear (Fin.cons c x') := Equiv.prod_comp e_c g
            rw [h1, prodLinear_def, Fin.prod_univ_succ]
            rfl
          have hcomb : MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S k (prodLinear xc)) =
              A + MvPolynomial.C (c : ℂ) * B := by
            rw [hxc_prod, add_mul, ← smul_eq_C_mul, multiAffinePoly_add, multiAffinePoly_smul,
              map_add, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
              Complex.coe_algebraMap]
          simpa only [hcomb] using ih (by omega) xc
        by_cases hB0 : B = 0
        · rw [hdecomp, hB0, map_zero, mul_zero, add_zero]
          have hlin0 : A = 0 ∨ A.IsHalfPlaneStable := by simpa using hlin_st 0
          rcases hlin0 with hA0 | hAst
          · left; rw [hA0, map_zero]
          · exact Or.inr (hAst.rename Fin.castSucc)
        · by_cases hex_c : ∃ c₀ : ℝ, A + MvPolynomial.C (c₀ : ℂ) * B = 0
          · obtain ⟨c₀, hc₀⟩ := hex_c
            have hA_eq : A = MvPolynomial.C (-(c₀ : ℂ)) * B := by
              rw [map_neg]; linear_combination hc₀
            have hB_st : B.IsHalfPlaneStable := by
              have h1 := hlin_st (c₀ + 1)
              have hsimp : A + MvPolynomial.C ((c₀ + 1 : ℝ) : ℂ) * B = B := by
                rw [hA_eq, Complex.ofReal_add, Complex.ofReal_one, map_neg, map_add, map_one]
                ring
              rw [hsimp] at h1
              exact h1.resolve_left hB0
            refine Or.inr (MvPolynomial.isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_)
            simp only [hdecomp, hA_eq, map_add, map_mul, MvPolynomial.eval_X,
              MvPolynomial.eval_rename, MvPolynomial.eval_C]
            have hfac : -(c₀ : ℂ) * MvPolynomial.eval (z ∘ Fin.castSucc) B +
                z (Fin.last (k + 1)) * MvPolynomial.eval (z ∘ Fin.castSucc) B =
                (z (Fin.last (k + 1)) - (c₀ : ℂ)) * MvPolynomial.eval (z ∘ Fin.castSucc) B := by
              ring
            rw [hfac]
            refine mul_ne_zero ?_ (hB_st.eval_ne_zero fun j ↦ hz j.castSucc)
            intro hzero
            have him := congrArg Complex.im hzero
            simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at him
            exact (hz (Fin.last (k + 1))).ne' him
          · push Not at hex_c
            have hB_st : B.IsHalfPlaneStable := by
              let pSeq : ℕ → MvPolynomial (Fin (k + 1)) ℂ := fun m ↦
                MvPolynomial.C ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
                  (A + MvPolynomial.C (((m + 1 : ℕ) : ℝ) : ℂ) * B)
              have hp_st : ∀ m : ℕ, (pSeq m).IsHalfPlaneStable := fun m ↦ by
                have hst_m := (hlin_st ((m + 1 : ℕ) : ℝ)).resolve_left (hex_c _)
                rw [MvPolynomial.isHalfPlaneStable_mul_iff, MvPolynomial.isHalfPlaneStable_C_iff]
                exact ⟨Complex.ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr
                  (Nat.succ_ne_zero m))), hst_m⟩
              have hp_deg : ∀ᶠ m : ℕ in atTop,
                  (pSeq m).totalDegree ≤ max A.totalDegree B.totalDegree := by
                refine Eventually.of_forall fun m ↦ ?_
                have hCB : (MvPolynomial.C (((m + 1 : ℕ) : ℝ) : ℂ) * B).totalDegree ≤
                    B.totalDegree := by
                  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
                  rw [MvPolynomial.totalDegree_C, zero_add]
                calc
                  (pSeq m).totalDegree ≤
                      (MvPolynomial.C ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)).totalDegree +
                        (A + MvPolynomial.C (((m + 1 : ℕ) : ℝ) : ℂ) * B).totalDegree :=
                    MvPolynomial.totalDegree_mul _ _
                  _ ≤ 0 + max A.totalDegree
                        ((MvPolynomial.C (((m + 1 : ℕ) : ℝ) : ℂ) * B).totalDegree) := by
                    rw [MvPolynomial.totalDegree_C]
                    exact Nat.add_le_add_left (MvPolynomial.totalDegree_add _ _) 0
                  _ ≤ max A.totalDegree B.totalDegree := by
                    rw [zero_add]
                    exact max_le_max le_rfl hCB
              have hp_coeff : ∀ μ, Tendsto (fun m ↦ (pSeq m).coeff μ) atTop (𝓝 (B.coeff μ)) := by
                intro μ
                have hrew : (fun m : ℕ ↦ (pSeq m).coeff μ) =
                    fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * A.coeff μ + B.coeff μ := by
                  ext m
                  have hm_ne : (((m + 1 : ℕ) : ℝ) : ℂ) ≠ 0 :=
                    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
                  calc
                    (pSeq m).coeff μ = (MvPolynomial.lcoeff ℂ μ) (pSeq m) :=
                      (MvPolynomial.lcoeff_apply _ _ _).symm
                    _ = ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) *
                          (A.coeff μ + (((m + 1 : ℕ) : ℝ) : ℂ) * B.coeff μ) := by
                      simp only [pSeq, ← MvPolynomial.smul_eq_C_mul, map_smul, map_add,
                        smul_eq_mul, MvPolynomial.lcoeff_apply]
                    _ = ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * A.coeff μ + B.coeff μ := by
                      simp only [Complex.ofReal_inv, Complex.ofReal_natCast]
                      field_simp [hm_ne]
                rw [hrew]
                have hinv : Tendsto (fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
                  (Complex.continuous_ofReal.tendsto 0).comp
                    (tendsto_inv_atTop_zero.comp
                      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
                simpa using (hinv.mul_const (A.coeff μ)).add tendsto_const_nhds
              exact (MvPolynomial.eq_zero_or_isHalfPlaneStable_of_totalDegree_le hp_deg hp_coeff
                (Eventually.of_forall hp_st).frequently).resolve_left hB0
            have hno_real : ∀ z ∈ MvPolynomial.upperHalfPolydomain (Fin (k + 1)),
                (MvPolynomial.eval z A / MvPolynomial.eval z B).im ≠ 0 := by
              intro z hz him0
              have hz' := MvPolynomial.mem_upperHalfPolydomain_iff.mp hz
              have hBz : MvPolynomial.eval z B ≠ 0 := hB_st.eval_ne_zero hz'
              set c : ℝ := (MvPolynomial.eval z A / MvPolynomial.eval z B).re
              have hc_eq : MvPolynomial.eval z A = -((-c : ℝ) : ℂ) * MvPolynomial.eval z B := by
                have hdiv_eq : MvPolynomial.eval z A / MvPolynomial.eval z B = (c : ℂ) :=
                  Complex.ext rfl (by simp [him0])
                have h1 := (div_eq_iff hBz).mp hdiv_eq
                push_cast; linear_combination h1
              have hst_c := (hlin_st (-c)).resolve_left (hex_c (-c))
              refine hst_c.eval_ne_zero hz' ?_
              simp only [map_add, map_mul, MvPolynomial.eval_C, hc_eq, Complex.ofReal_neg]
              ring
            have hex_pos : ∃ z₀ ∈ MvPolynomial.upperHalfPolydomain (Fin (k + 1)),
                0 < (MvPolynomial.eval z₀ A / MvPolynomial.eval z₀ B).im := by
              let zSeq : ℕ → Fin (k + 1) → ℂ := fun m ↦
                Fin.cons Complex.I fun j : Fin k ↦
                  (y j : ℂ) + Complex.I / ((m + 1 : ℕ) : ℂ)
              have hz_mem : ∀ m : ℕ, zSeq m ∈ MvPolynomial.upperHalfPolydomain (Fin (k + 1)) := by
                intro m
                refine MvPolynomial.mem_upperHalfPolydomain_iff.mpr fun j ↦ ?_
                refine Fin.cases (by simp [zSeq]) (fun i ↦ ?_) j
                simp only [zSeq, Fin.cons_succ, Complex.add_im, Complex.ofReal_im, zero_add]
                have heq : (Complex.I / ((m + 1 : ℕ) : ℂ)).im = (((m + 1 : ℕ) : ℝ))⁻¹ := by
                  rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.I_im, one_div]
                rw [heq]; positivity
              let zLim : Fin (k + 1) → ℂ := Fin.cons Complex.I fun j : Fin k ↦ (y j : ℂ)
              have hz_lim : Tendsto zSeq atTop (𝓝 zLim) := by
                refine tendsto_pi_nhds.mpr fun j ↦ Fin.cases (by simp [zSeq, zLim]) (fun i ↦ ?_) j
                simp only [zSeq, zLim, Fin.cons_succ]
                have h0 : Tendsto (fun m : ℕ ↦ Complex.I / ((m + 1 : ℕ) : ℂ)) atTop (𝓝 0) := by
                  have hinv : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
                    tendsto_inv_atTop_zero.comp
                      ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
                  have hcoe := (Complex.continuous_ofReal.tendsto 0).comp hinv
                  have hmul := (tendsto_const_nhds (x := Complex.I)).mul hcoe
                  simp only [Function.comp_def, Complex.ofReal_zero, mul_zero] at hmul
                  exact hmul.congr fun m ↦ by simp [div_eq_mul_inv]
                simpa using tendsto_const_nhds.add h0
              have hev_y : ∀ r' : ℝ[X],
                  MvPolynomial.eval zLim
                    (MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S k r')) =
                    aeval Complex.I (S (prodLinear y * r')) := fun r' ↦ by
                have hy_sum : prodLinear y =
                    ∑ I : Finset (Fin k), (∏ j ∈ I, y j) • X ^ (k - I.card) := by
                  have hcomm : prodLinear y = ∏ j : Fin k, (C (y j) + X) := by
                    rw [prodLinear_def]
                    exact Finset.prod_congr rfl fun j _ ↦ add_comm X (C (y j))
                  rw [hcomm, Finset.prod_add]
                  refine Finset.sum_congr rfl fun I _ ↦ ?_
                  have hcompl : ((Finset.univ : Finset (Fin k)) \ I).card = k - I.card := by
                    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
                  rw [Finset.prod_const, hcompl, ← map_prod, ← smul_eq_C_mul]
                rw [hy_sum, Finset.sum_mul, map_sum, map_sum, multiAffinePoly, map_sum, map_sum]
                refine Finset.sum_congr rfl fun I _ ↦ ?_
                rw [smul_mul_assoc, map_smul, map_smul, Complex.real_smul, map_mul, map_mul,
                  map_prod, map_prod]
                have haeval_I : MvPolynomial.eval zLim
                    (MvPolynomial.map (algebraMap ℝ ℂ)
                      (aeval (MvPolynomial.X (0 : Fin (k + 1)) : MvPolynomial (Fin (k + 1)) ℝ)
                        (S (X ^ (k - I.card) * r')))) =
                    aeval Complex.I (S (X ^ (k - I.card) * r')) := by
                  induction (S (X ^ (k - I.card) * r')) using Polynomial.induction_on' with
                  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
                  | monomial m a => simp [zLim]
                rw [haeval_I]
                have hprod_z : (∏ x ∈ I, MvPolynomial.eval zLim (MvPolynomial.X x.succ)) =
                    ((∏ j ∈ I, y j : ℝ) : ℂ) := by
                  rw [Complex.ofReal_prod]
                  exact Finset.prod_congr rfl fun j _ ↦ by simp [zLim]
                simp only [MvPolynomial.map_X]
                rw [hprod_z, mul_comm]
              have hA_lim : MvPolynomial.eval zLim A =
                  aeval Complex.I (S (X * (prodLinear y * r))) := by
                rw [show A = _ from rfl, hev_y (X * r), mul_left_comm]
              have hB_lim : MvPolynomial.eval zLim B =
                  aeval Complex.I (S (prodLinear y * r)) := hev_y r
              have hcont_im : Continuous fun z : Fin (k + 1) → ℂ ↦
                  (MvPolynomial.eval z A * starRingEnd ℂ (MvPolynomial.eval z B)).im :=
                Complex.continuous_im.comp ((MvPolynomial.continuous_eval A).mul
                  (Complex.continuous_conj.comp (MvPolynomial.continuous_eval B)))
              have htend_im : Tendsto
                  (fun m ↦ (MvPolynomial.eval (zSeq m) A *
                    starRingEnd ℂ (MvPolynomial.eval (zSeq m) B)).im)
                  atTop (𝓝 (wronskianVal S (prodLinear y * r))) := by
                have h := (hcont_im.tendsto zLim).comp hz_lim
                rwa [hA_lim, hB_lim] at h
              obtain ⟨m₀, hm₀⟩ := ((tendsto_order.mp htend_im).1 0 hy_pos).exists
              refine ⟨zSeq m₀, hz_mem m₀, ?_⟩
              have hBm₀ : MvPolynomial.eval (zSeq m₀) B ≠ 0 :=
                hB_st.eval_ne_zero (MvPolynomial.mem_upperHalfPolydomain_iff.mp (hz_mem m₀))
              rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc,
                Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
              exact mul_pos hm₀ (inv_pos.mpr (Complex.normSq_pos.mpr hBm₀))
            obtain ⟨z₀, hz₀, hpos₀⟩ := hex_pos
            have hall_pos : ∀ z ∈ MvPolynomial.upperHalfPolydomain (Fin (k + 1)),
                0 < (MvPolynomial.eval z A / MvPolynomial.eval z B).im := by
              intro z hz
              by_contra hle
              push Not at hle
              have hlt : (MvPolynomial.eval z A / MvPolynomial.eval z B).im < 0 :=
                lt_of_le_of_ne hle (hno_real z hz)
              let g_im : (Fin (k + 1) → ℂ) → ℝ :=
                fun w ↦ (MvPolynomial.eval w A / MvPolynomial.eval w B).im
              have hg_cont : ContinuousOn g_im
                  (MvPolynomial.upperHalfPolydomain (Fin (k + 1))) :=
                Complex.continuous_im.comp_continuousOn
                  ((MvPolynomial.continuous_eval A).continuousOn.div
                    (MvPolynomial.continuous_eval B).continuousOn
                    fun w hw ↦ hB_st.eval_ne_zero (MvPolynomial.mem_upperHalfPolydomain_iff.mp hw))
              obtain ⟨w₀, hw₀, hw0⟩ :=
                (MvPolynomial.isPreconnected_upperHalfPolydomain (Fin (k + 1))).intermediate_value
                  hz hz₀ hg_cont ⟨hlt.le, hpos₀.le⟩
              exact hno_real w₀ hw₀ hw0
            refine Or.inr (MvPolynomial.isHalfPlaneStable_iff_forall.mpr fun z hz ↦ ?_)
            rw [hdecomp, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_rename,
              MvPolynomial.eval_rename]
            have hz_init : z ∘ Fin.castSucc ∈ MvPolynomial.upperHalfPolydomain (Fin (k + 1)) :=
              MvPolynomial.mem_upperHalfPolydomain_iff.mpr fun j ↦ hz (Fin.castSucc j)
            have hBz : MvPolynomial.eval (z ∘ Fin.castSucc) B ≠ 0 :=
              hB_st.eval_ne_zero fun j ↦ hz (Fin.castSucc j)
            intro hzero
            have hdiv : MvPolynomial.eval (z ∘ Fin.castSucc) A /
                MvPolynomial.eval (z ∘ Fin.castSucc) B + z (Fin.last (k + 1)) = 0 := by
              field_simp [hBz]; linear_combination hzero
            have him := congrArg Complex.im hdiv
            rw [Complex.add_im, Complex.zero_im] at him
            linarith [hall_pos (z ∘ Fin.castSucc) hz_init, hz (Fin.last (k + 1))]
      by_cases hex_y : ∃ y : Fin k → ℝ, 0 < wronskianVal S (prodLinear y * prodLinear x)
      · exact step_pos x hex_y
      · have hex_seq : ∀ m : ℕ, ∃ x' ∈ Metric.ball x (((m + 1 : ℕ) : ℝ))⁻¹,
            ∃ y : Fin k → ℝ, 0 < wronskianVal S (prodLinear y * prodLinear x') := by
          intro m
          by_contra hnone
          push Not at hnone
          let e_split : Fin k ⊕ Fin (n - (k + 1)) ≃ Fin (n - 1) :=
            finSumFinEquiv.trans (finCongr (by omega))
          let U : Set (Fin (n - 1) → ℝ) :=
            {t | (fun l : Fin (n - (k + 1)) ↦ t (e_split (Sum.inr l))) ∈
              Metric.ball x (((m + 1 : ℕ) : ℝ))⁻¹}
          have hU_open : IsOpen U :=
            isOpen_ball.preimage (continuous_pi fun l ↦ continuous_apply (e_split (Sum.inr l)))
          have hU_ne : U.Nonempty := by
            let t₀ : Fin (n - 1) → ℝ :=
              Sum.elim (fun _ : Fin k ↦ (0 : ℝ)) x ∘ e_split.symm
            refine ⟨t₀, ?_⟩
            have hproj : (fun l ↦ t₀ (e_split (Sum.inr l))) = x := by ext l; simp [t₀]
            change (fun l ↦ t₀ (e_split (Sum.inr l))) ∈ Metric.ball x (((m + 1 : ℕ) : ℝ))⁻¹
            rw [hproj]
            exact mem_ball_self (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos m)))
          refine hW_ne (MvPolynomial.eq_zero_of_eval_eq_zero_on_nonempty_open hU_open hU_ne
            fun t ht ↦ ?_)
          let y_t : Fin k → ℝ := fun i ↦ t (e_split (Sum.inl i))
          let x_t : Fin (n - (k + 1)) → ℝ := fun l ↦ t (e_split (Sum.inr l))
          have hprod_t : prodLinear t = prodLinear y_t * prodLinear x_t := by
            rw [prodLinear_def, ← e_split.prod_comp, Fintype.prod_sum_type]
            rfl
          have hle := hnone x_t ht y_t
          have hge := hnonneg t
          rw [eval_wronskianMvPoly, hprod_t] at hge ⊢
          linarith
        choose xSeq hx_ball hy_seq using hex_seq
        have hx_tendsto : Tendsto xSeq atTop (𝓝 x) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hinv : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
          obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hinv ε hε
          refine ⟨M, fun m hm ↦ (mem_ball.mp (hx_ball m)).trans ?_⟩
          have hpos : (0 : ℝ) < (((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
          have h1 := hM m hm
          rwa [Real.dist_eq, sub_zero, abs_of_pos hpos] at h1
        obtain ⟨D, hdeg, hcoeff⟩ := multiAffinePoly_totalDegree_and_tendsto S hk hx_tendsto
        let QSeq : ℕ → MvPolynomial (Fin (k + 2)) ℂ := fun m ↦
          MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S (k + 1) (prodLinear (xSeq m)))
        by_cases hfreq0 : ∃ᶠ m in atTop, QSeq m = 0
        · left
          ext μ
          have hc_tendsto := hcoeff μ
          have hc0 : ∃ᶠ m in atTop, (QSeq m).coeff μ = 0 :=
            hfreq0.mono fun m hm ↦ by simp [hm]
          simpa using tendsto_nhds_unique_of_frequently_eq hc_tendsto tendsto_const_nhds hc0
        · rw [Filter.not_frequently] at hfreq0
          have hfreq_st : ∃ᶠ m in atTop, (QSeq m).IsHalfPlaneStable :=
            (hfreq0.mono fun m hm ↦ (step_pos (xSeq m) (hy_seq m)).resolve_left hm).frequently
          exact MvPolynomial.eq_zero_or_isHalfPlaneStable_of_totalDegree_le
            (Eventually.of_forall hdeg) hcoeff hfreq_st
  let xEmpty : Fin (n - n) → ℝ := fun _ ↦ 0
  have hn_res := hind n le_rfl xEmpty
  have hprod0 : prodLinear xEmpty = 1 := by
    rw [prodLinear_def]
    exact Finset.prod_eq_one fun j _ ↦ Fin.elim0 (Fin.cast (Nat.sub_self n) j)
  rw [hprod0] at hn_res
  refine hn_res.resolve_left fun h0 ↦ ?_
  have hreal0 : multiAffinePoly S n 1 = 0 :=
    MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h0)
  have hSt_zero : ∀ t : ℝ, S ((X + C t) ^ n) = 0 := fun t ↦ by
    let v_t : Fin (n + 1) → ℝ[X] := Fin.cons X fun _ : Fin n ↦ C t
    have hev := congrArg (MvPolynomial.aeval v_t) hreal0
    rw [map_zero] at hev
    have hlhs : MvPolynomial.aeval v_t (multiAffinePoly S n 1) = S ((X + C t) ^ n) := by
      have hpow : (X + C t) ^ n = ∑ I : Finset (Fin n), t ^ I.card • X ^ (n - I.card) := by
        have h1 : (X + C t) ^ n = ∏ _j : Fin n, (C t + X) := by
          rw [add_comm X (C t)]; simp
        rw [h1, Finset.prod_add]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        have hcompl : ((Finset.univ : Finset (Fin n)) \ I).card = n - I.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_const, Finset.prod_const, hcompl, ← C_pow, ← smul_eq_C_mul]
      rw [multiAffinePoly, map_sum, hpow, map_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      have haeval_0 : MvPolynomial.aeval v_t
          (aeval (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ)
            (S (X ^ (n - I.card) * 1))) =
          S (X ^ (n - I.card)) := by
        rw [mul_one]
        induction (S (X ^ (n - I.card))) using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, hf, hg]
        | monomial m a => simp [v_t, algebraMap_eq, C_mul_X_pow_eq_monomial]
      rw [map_mul, haeval_0, map_prod, map_smul, smul_eq_C_mul]
      have hprod_vt :
          (∏ x ∈ I,
            MvPolynomial.aeval v_t (MvPolynomial.X x.succ : MvPolynomial (Fin (n + 1)) ℝ)) =
          C (t ^ I.card) := by
        simp [v_t, C_pow]
      rw [hprod_vt, mul_comm]
    rwa [hlhs] at hev
  exact hli2.ne_zero 0 (eq_zero_of_forall_apply_X_add_C_pow_eq_zero S n hSt_zero hf₀)

private lemma isRealStableBivariate_approxSymbolPoly_of_multiAffine {S : ℝ[X] →ₗ[ℝ] ℝ[X]}
    {n : ℕ} (hn : 1 ≤ n)
    (hst : (MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S n 1)).IsHalfPlaneStable) :
    IsRealStableBivariate (approxSymbolPoly S n) := by
  intro z w hz hw
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : n ≠ 0 := by omega
  have hn_c : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  set u : ℂ := -(n : ℂ) / w
  have hu_im : 0 < u.im := by
    have heq : u = (n : ℝ) * (-w⁻¹) := by simp [u, div_eq_mul_inv]
    rw [heq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
    exact mul_pos hn_pos (div_pos hw (Complex.normSq_pos.mpr hw0))
  let v : Fin (n + 1) → ℂ := Fin.cons z fun _ : Fin n ↦ u
  have hv_im : ∀ i : Fin (n + 1), 0 < (v i).im := fun i ↦
    Fin.cases hz (fun _ ↦ hu_im) i
  have hne := hst.eval_ne_zero hv_im
  have hev_v : MvPolynomial.eval v (MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S n 1)) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * aeval z (S (X ^ k)) * u ^ (n - k) := by
    rw [multiAffinePoly, map_sum, map_sum]
    have hterm : ∀ I : Finset (Fin n),
        MvPolynomial.eval v (MvPolynomial.map (algebraMap ℝ ℂ)
          (aeval (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ)
            (S (X ^ (n - I.card) * 1)) * ∏ j ∈ I, MvPolynomial.X j.succ)) =
          aeval z (S (X ^ (n - I.card))) * u ^ I.card := fun I ↦ by
      rw [mul_one, map_mul, map_mul, map_prod, map_prod]
      have haeval_z : MvPolynomial.eval v
          (MvPolynomial.map (algebraMap ℝ ℂ)
            (aeval (MvPolynomial.X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ)
              (S (X ^ (n - I.card))))) =
          aeval z (S (X ^ (n - I.card))) := by
        induction (S (X ^ (n - I.card))) using Polynomial.induction_on' with
        | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
        | monomial m a => simp [v]
      rw [haeval_z]
      simp [v]
    simp_rw [hterm]
    have hcard_sum : (∑ I : Finset (Fin n), aeval z (S (X ^ (n - I.card))) * u ^ I.card) =
        ∑ m ∈ Finset.range (n + 1),
          ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = m),
            aeval z (S (X ^ (n - I.card))) * u ^ I.card := by
      symm
      refine Finset.sum_fiberwise_of_maps_to (fun I _ ↦ Finset.mem_range.mpr ?_) _
      have hle : I.card ≤ n := by simpa using Finset.card_le_univ I
      omega
    rw [hcard_sum]
    have hpowerset : ∀ m ∈ Finset.range (n + 1),
        (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = m),
            aeval z (S (X ^ (n - I.card))) * u ^ I.card) =
          (n.choose m : ℂ) * aeval z (S (X ^ (n - m))) * u ^ m := fun m _ ↦ by
      have hcongr : (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) ↦ I.card = m),
            aeval z (S (X ^ (n - I.card))) * u ^ I.card) =
          ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            aeval z (S (X ^ (n - m))) * u ^ m := by
        refine Finset.sum_bij (fun I _ ↦ I)
          (fun I hI ↦
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, (Finset.mem_filter.mp hI).2⟩)
          (fun _ _ _ _ h ↦ h)
          (fun I hI ↦ ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I,
            (Finset.mem_powersetCard.mp hI).2⟩, rfl⟩)
          fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc]
    rw [Finset.sum_congr rfl hpowerset]
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hkn, Nat.choose_symm hkn]
  have hrel : MvPolynomial.aeval ![z, w] (approxSymbolPoly S n) =
      (-w / (n : ℂ)) ^ n *
        MvPolynomial.eval v (MvPolynomial.map (algebraMap ℝ ℂ) (multiAffinePoly S n 1)) := by
    rw [aeval_approxSymbolPoly, hev_v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow_id : (-w / (n : ℂ)) ^ n * u ^ (n - k) =
        ((-1 : ℂ) ^ k / ((n : ℂ) ^ k)) * w ^ k := by
      have hsplit : (-w / (n : ℂ)) ^ n =
          (-w / (n : ℂ)) ^ k * (-w / (n : ℂ)) ^ (n - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]
      have hcancel : (-w / (n : ℂ)) ^ (n - k) * u ^ (n - k) = 1 := by
        rw [← mul_pow]
        have h1 : (-w / (n : ℂ)) * u = 1 := by
          dsimp only [u]; field_simp [hw0, hn_c]
        rw [h1, one_pow]
      rw [hsplit, mul_assoc, hcancel, mul_one, div_pow, neg_pow]
      ring
    calc
      ((n.choose k : ℂ) / (n : ℂ) ^ k * (-1 : ℂ) ^ k) * aeval z (S (X ^ k)) * w ^ k =
          (n.choose k : ℂ) * aeval z (S (X ^ k)) *
            (((-1 : ℂ) ^ k / (n : ℂ) ^ k) * w ^ k) := by ring
      _ = (n.choose k : ℂ) * aeval z (S (X ^ k)) * ((-w / (n : ℂ)) ^ n * u ^ (n - k)) := by
          rw [hpow_id]
      _ = (-w / (n : ℂ)) ^ n * ((n.choose k : ℂ) * aeval z (S (X ^ k)) * u ^ (n - k)) := by ring
  rw [hrel]
  exact mul_ne_zero (pow_ne_zero n (div_ne_zero (neg_ne_zero.mpr hw0) hn_c)) hne

/-- **Finite-degree rescaled symbol necessity above rank two**: if `T : ℝ[X] →ₗ[ℝ] ℝ[X]` preserves
hyperbolicity, `2 ≤ n`, and there exist `f₀, f₁, f₂` of degree at most `n` with `T f₀, T f₁, T f₂`
linearly independent over `ℝ`, then either `approxSymbolPoly T n` or
`approxSymbolPoly (T.comp compNegX) n` is real stable. -/
theorem IsHyperbolicityPreserver.isRealStableBivariate_approxSymbolPoly_or_compNegX
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : IsHyperbolicityPreserver T) {n : ℕ} (hn : 2 ≤ n)
    {f₀ f₁ f₂ : ℝ[X]} (hf₀ : f₀.degree ≤ n) (hf₁ : f₁.degree ≤ n) (hf₂ : f₂.degree ≤ n)
    (hli : LinearIndependent ℝ ![T f₀, T f₁, T f₂]) :
    IsRealStableBivariate (approxSymbolPoly T n) ∨
      IsRealStableBivariate (approxSymbolPoly (T.comp compNegX) n) := by
  by_cases hnonneg : ∀ t : Fin (n - 1) → ℝ, 0 ≤ MvPolynomial.eval t (wronskianMvPoly T (n - 1))
  · left
    have hli2 : LinearIndependent ℝ ![T f₀, T f₁] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h3 := Fintype.linearIndependent_iff.mp hli ![g 0, g 1, 0]
        (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg)
      intro i; fin_cases i <;> [exact h3 0; exact h3 1]
    exact isRealStableBivariate_approxSymbolPoly_of_multiAffine (by omega)
      (isHalfPlaneStable_multiAffinePoly_of_wronskian_nonneg hT hn hf₀ hf₁ hli2 hnonneg)
  · right
    push Not at hnonneg
    obtain ⟨tNeg, htNeg⟩ := hnonneg
    have hle_all : ∀ t : Fin (n - 1) → ℝ, MvPolynomial.eval t (wronskianMvPoly T (n - 1)) ≤ 0 := by
      intro t
      by_contra hgt; push Not at hgt
      exact hT.not_exists_pos_and_neg_wronskianMvPoly hn hf₀ hf₁ hf₂ hli hgt htNeg
    let S : ℝ[X] →ₗ[ℝ] ℝ[X] := T.comp compNegX
    have hS : IsHyperbolicityPreserver S := fun p hp ↦ hT (compNegX p) hp.compNegX
    have hdeg_neg : ∀ p : ℝ[X], (compNegX p).degree ≤ p.degree := fun p ↦ by
      by_cases hp0 : p = 0
      · simp [hp0]
      · rw [degree_eq_natDegree hp0]
        refine degree_le_natDegree.trans (Nat.cast_le.mpr ?_)
        rw [compNegX_apply]
        exact natDegree_comp_le.trans (by simp)
    have hli_S : LinearIndependent ℝ ![S (compNegX f₀), S (compNegX f₁)] := by
      have heq : ![S (compNegX f₀), S (compNegX f₁)] = ![T f₀, T f₁] := by
        ext i
        fin_cases i <;> simp only [S, LinearMap.comp_apply, compNegX_compNegX]
      rw [heq]
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h3 := Fintype.linearIndependent_iff.mp hli ![g 0, g 1, 0]
        (by simpa [Fin.sum_univ_three, Fin.sum_univ_two] using hg)
      intro i; fin_cases i <;> [exact h3 0; exact h3 1]
    have hS_nonneg : ∀ t : Fin (n - 1) → ℝ,
        0 ≤ MvPolynomial.eval t (wronskianMvPoly S (n - 1)) := by
      intro t
      rw [eval_wronskianMvPoly]
      set ε : ℝ := (-1 : ℝ) ^ (n - 1)
      have hsq : ε * ε = 1 := by
        dsimp only [ε]; rw [← mul_pow]; norm_num
      have hcomp_prod : compNegX (prodLinear t) = ε • prodLinear (-t) := by
        rw [compNegX_def, AlgHom.toLinearMap_apply, prodLinear_def, map_prod]
        have hfac : (∏ x : Fin (n - 1), aeval (-X : ℝ[X]) (X + C (t x))) =
            ∏ x : Fin (n - 1), ((-1 : ℝ[X]) * (X + C ((-t) x))) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [map_add, aeval_X, aeval_C, algebraMap_eq, Pi.neg_apply, map_neg]
          ring
        rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_C_mul]
        have hneg1 : (-1 : ℝ[X]) ^ (n - 1) = C ε := by simp [ε]
        rw [hneg1, prodLinear_def]
      have hcomp_X : compNegX (X * prodLinear t) = (-ε) • (X * prodLinear (-t)) := by
        have hmul : compNegX (X * prodLinear t) = (-X) * compNegX (prodLinear t) := by
          simp [compNegX_def]
        rw [hmul, hcomp_prod, mul_smul_comm, neg_mul, smul_neg, ← neg_smul]
      have hw_flip : wronskianVal S (prodLinear t) = -wronskianVal T (prodLinear (-t)) := by
        simp only [wronskianVal_def, S, LinearMap.comp_apply, hcomp_X, hcomp_prod, map_smul,
          Complex.real_smul, Complex.ofReal_neg, Complex.mul_im, Complex.conj_re,
          Complex.conj_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
          Complex.neg_im]
        linear_combination
          (((aeval Complex.I (T (X * prodLinear (-t)))).re *
              (aeval Complex.I (T (prodLinear (-t)))).im -
            (aeval Complex.I (T (X * prodLinear (-t)))).im *
              (aeval Complex.I (T (prodLinear (-t)))).re)) * hsq
      rw [hw_flip]
      have hle := hle_all (-t)
      rw [eval_wronskianMvPoly] at hle
      linarith
    exact isRealStableBivariate_approxSymbolPoly_of_multiAffine (by omega)
      (isHalfPlaneStable_multiAffinePoly_of_wronskian_nonneg hS hn
        ((hdeg_neg f₀).trans hf₀) ((hdeg_neg f₁).trans hf₁) hli_S hS_nonneg)

private noncomputable def strictMonoSeq {P : ℕ → Prop} [DecidablePred P]
    (h : ∀ k, ∃ n ≥ k, P n) : ℕ → ℕ
  | 0 => Nat.find (h 0)
  | m + 1 => Nat.find (h (strictMonoSeq h m + 1))

private lemma exists_strictMono_of_frequently {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ m, P (idx m) := by
  classical
  rw [Filter.frequently_atTop] at h
  have hP : ∀ m, P (strictMonoSeq h m) := by
    intro m; cases m with
    | zero => rw [strictMonoSeq]; exact (Nat.find_spec (h 0)).2
    | succ m => rw [strictMonoSeq]; exact (Nat.find_spec (h (strictMonoSeq h m + 1))).2
  have hlt : ∀ m, strictMonoSeq h m < strictMonoSeq h (m + 1) := fun m ↦ by
    rw [strictMonoSeq]
    exact Nat.lt_of_succ_le (Nat.find_spec (h (strictMonoSeq h m + 1))).1
  exact ⟨strictMonoSeq h, strictMono_nat_of_lt_succ hlt, hP⟩

/-- If `T : ℝ[X] →ₗ[ℝ] ℝ[X]` preserves hyperbolicity and is not a rank-at-most-two interlacing
operator, then `T ≠ 0` and there exists a strictly increasing sequence `idx : ℕ → ℕ` along which
either every `approxSymbolPoly T (idx m)` is real stable or every
`approxSymbolPoly (T.comp compNegX) (idx m)` is real stable. -/
theorem IsHyperbolicityPreserver.exists_strictMono_approxSymbolPoly_isRealStableBivariate
    {T : ℝ[X] →ₗ[ℝ] ℝ[X]} (hT : IsHyperbolicityPreserver T)
    (hnot : ¬ IsRankAtMostTwoInterlacingOp T) :
    T ≠ 0 ∧
      ((∃ idx : ℕ → ℕ, StrictMono idx ∧ ∀ m, IsRealStableBivariate (approxSymbolPoly T (idx m))) ∨
        (∃ idx : ℕ → ℕ, StrictMono idx ∧
          ∀ m, IsRealStableBivariate (approxSymbolPoly (T.comp compNegX) (idx m)))) := by
  have hex3 : ∃ f₀ f₁ f₂ : ℝ[X], LinearIndependent ℝ ![T f₀, T f₁, T f₂] := by
    by_contra hno3
    exact hnot (hT.isRankAtMostTwoInterlacingOp_of_not_exists_three hno3)
  obtain ⟨f₀, f₁, f₂, hli⟩ := hex3
  have hT_ne : T ≠ 0 := by
    intro h0; subst h0
    exact hli.ne_zero 0 rfl
  refine ⟨hT_ne, ?_⟩
  set N₀ : ℕ := max (max f₀.natDegree f₁.natDegree) (max f₂.natDegree 2)
  have hall : ∀ n ≥ N₀,
      IsRealStableBivariate (approxSymbolPoly T n) ∨
        IsRealStableBivariate (approxSymbolPoly (T.comp compNegX) n) := fun n hn ↦
    hT.isRealStableBivariate_approxSymbolPoly_or_compNegX
      ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
      (degree_le_natDegree.trans
        (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_left _ _).trans hn))))
      (degree_le_natDegree.trans
        (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_left _ _).trans hn))))
      (degree_le_natDegree.trans
        (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hn))))
      hli
  by_cases hfreq : ∃ᶠ n in atTop, IsRealStableBivariate (approxSymbolPoly T n)
  · exact Or.inl (exists_strictMono_of_frequently hfreq)
  · refine Or.inr (exists_strictMono_of_frequently
      (P := fun n ↦ IsRealStableBivariate (approxSymbolPoly (T.comp compNegX) n)) ?_)
    rw [Filter.not_frequently] at hfreq
    exact ((eventually_ge_atTop N₀).and hfreq).mono
      (fun n ⟨hn, hnotT⟩ ↦ (hall n hn).resolve_left hnotT) |>.frequently

end Polynomial
