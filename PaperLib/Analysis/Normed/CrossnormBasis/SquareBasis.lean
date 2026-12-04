module

public import PaperLib.Analysis.Normed.CrossnormBasis.Completion

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Nat.Pairing
import TauCeti.Analysis.Normed.Operator.Dense

/-!
# Singer's Square-Ordering Schauder Basis Theorem and Non-Uniform Crossnorms

When `E` and `F` are Banach spaces over `ℝ` or `ℂ` equipped with conditional Schauder bases and `α`
is a uniform reasonable crossnorm, Singer's square-ordering theorem (1970) shows that the pure
basis tensors ordered along Szudzik's square pairing `Nat.pair` / `Nat.unpair` form a conditional
Schauder basis of `PaperLib.TensorProduct.CompletedCrossnormTensor α`. Conversely, on
`H = EuclideanSpace ℝ (Fin 2)` we construct an explicit reasonable crossnorm
(`PaperLib.TensorProduct.modCrossnormFinTwo`) that fails endomorphism uniformity, demonstrating
sharpness of the uniformity hypothesis.

## Main definitions

- `PaperLib.TensorProduct.CompletedCrossnormTensor.schauderBasis`: Singer's square-ordered
  Schauder basis on `PaperLib.TensorProduct.CompletedCrossnormTensor α` built from Schauder bases
  of `E` and `F` along `Nat.unpair`.
- `PaperLib.TensorProduct.modCrossnormFinTwo`: modulus-of-coordinates reasonable crossnorm on
  `EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)`.
- `PaperLib.TensorProduct.rotPiFourFinTwo`: orthogonal `π/4` reflection/rotation operator on
  `EuclideanSpace ℝ (Fin 2)` witnessing failure of uniformity.

## Main results

- `PaperLib.TensorProduct.CompletedCrossnormTensor.schauderBasis_apply`,
  `PaperLib.TensorProduct.CompletedCrossnormTensor.schauderBasis_coord`: explicit basis vectors
  and coordinate functionals of Singer's square-ordered Schauder basis.
- `PaperLib.TensorProduct.isReasonableCrossnorm_modCrossnormFinTwo`,
  `PaperLib.TensorProduct.not_isUniformCrossnorm_modCrossnormFinTwo`: proof that
  `PaperLib.TensorProduct.modCrossnormFinTwo` is a reasonable crossnorm that fails endomorphism
  uniformity.

## References

- B. R. Gelbaum and J. Gil de Lamadrid, *Bases of tensor products of Banach spaces*, Pacific
  Journal of Mathematics 11 (1961), 1281–1286, DOI: 10.2140/pjm.1961.11.1281.
- J. R. Holub, *Tensor product bases and tensor diagonals*, Transactions of the American
  Mathematical Society 151 (1970), 563–579, DOI: 10.1090/s0002-9947-1970-0279564-2.
- B. Simon, *Uniform crossnorms*, Pacific Journal of Mathematics 46 (1973), 555–560,
  DOI: 10.2140/pjm.1973.46.555.
- J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I: Sequence Spaces*, Springer,
  1977, DOI: 10.1007/978-3-642-66557-8.
- R. A. Ryan, *Introduction to Tensor Products of Banach Spaces*, Springer Monographs in
  Mathematics, Springer, 2002, DOI: 10.1007/978-1-4471-3903-4.
-/

public section

open Filter Set UniformSpace
open scoped NNReal TensorProduct Topology

namespace PaperLib.TensorProduct

open _root_.TensorProduct

/-! ### Singer's Square-Ordering Schauder Basis Theorem -/

section SingerSquareBasis

private lemma nat_pair_lt_sq_iff {i j n : ℕ} :
    Nat.pair i j < n * n ↔ i < n ∧ j < n := by
  constructor
  · intro h
    by_cases hij : i < j
    · rw [Nat.pair, ite_eq_left hij] at h
      have hjn : j < n := by
        by_contra hge
        have hle : n * n ≤ j * j := Nat.mul_self_le_mul_self (not_lt.1 hge)
        omega
      exact ⟨hij.trans hjn, hjn⟩
    · rw [Nat.pair, ite_eq_right hij] at h
      have hin : i < n := by
        by_contra hge
        have hle : n * n ≤ i * i := Nat.mul_self_le_mul_self (not_lt.1 hge)
        omega
      exact ⟨hin, (not_lt.1 hij).trans_lt hin⟩
  · rintro ⟨hi, hj⟩
    have hmax : max i j + 1 ≤ n := by omega
    calc Nat.pair i j < (max i j + 1) ^ 2 := Nat.pair_lt_max_add_one_sq i j
      _ = (max i j + 1) * (max i j + 1) := sq _
      _ ≤ n * n := Nat.mul_self_le_mul_self hmax

private lemma image_unpair_range_bottom {n r : ℕ} (hr : r ≤ n) :
    (Finset.range (n * n + r)).image Nat.unpair =
      Finset.range n ×ˢ Finset.range n ∪ Finset.range r ×ˢ {n} := by
  ext ⟨i, j⟩
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, hku⟩
    have hpair : Nat.pair i j = k := Nat.pair_eq_of_unpair_eq hku
    rw [← hpair] at hk
    by_cases hij : i < j
    · rw [Nat.pair, ite_eq_left hij] at hk
      rcases lt_trichotomy j n with hjn | rfl | hnj
      · exact Or.inl ⟨hij.trans hjn, hjn⟩
      · exact Or.inr ⟨by omega, rfl⟩
      · have hle : (n + 1) * (n + 1) ≤ j * j := Nat.mul_self_le_mul_self hnj
        nlinarith
    · rw [Nat.pair, ite_eq_right hij] at hk
      have hin : i < n := by
        by_contra hge
        have hle : n * n ≤ i * i := Nat.mul_self_le_mul_self (not_lt.1 hge)
        nlinarith
      exact Or.inl ⟨hin, (not_lt.1 hij).trans_lt hin⟩
  · intro hmem
    refine ⟨Nat.pair i j, ?_, Nat.unpair_pair i j⟩
    rcases hmem with ⟨hi, hj⟩ | ⟨hi, hj_eq⟩
    · exact (nat_pair_lt_sq_iff.2 ⟨hi, hj⟩).trans_le (Nat.le_add_right _ _)
    · subst hj_eq
      have hij : i < j := by omega
      rw [Nat.pair, ite_eq_left hij]
      omega

private lemma image_unpair_range_right {n s : ℕ} (hs : s ≤ n + 1) :
    (Finset.range (n * n + n + s)).image Nat.unpair =
      Finset.range n ×ˢ Finset.range (n + 1) ∪ {n} ×ˢ Finset.range s := by
  ext ⟨i, j⟩
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union, Finset.mem_product,
    Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, hku⟩
    have hpair : Nat.pair i j = k := Nat.pair_eq_of_unpair_eq hku
    rw [← hpair] at hk
    by_cases hij : i < j
    · rw [Nat.pair, ite_eq_left hij] at hk
      rcases lt_trichotomy j n with hjn | rfl | hnj
      · exact Or.inl ⟨hij.trans hjn, by omega⟩
      · exact Or.inl ⟨hij, by omega⟩
      · have hle : (n + 1) * (n + 1) ≤ j * j := Nat.mul_self_le_mul_self hnj
        nlinarith
    · rw [Nat.pair, ite_eq_right hij] at hk
      rcases lt_trichotomy i n with hin | rfl | hni
      · exact Or.inl ⟨hin, by omega⟩
      · exact Or.inr ⟨rfl, by omega⟩
      · have hle : (n + 1) * (n + 1) ≤ i * i := Nat.mul_self_le_mul_self hni
        nlinarith
  · intro hmem
    refine ⟨Nat.pair i j, ?_, Nat.unpair_pair i j⟩
    rcases hmem with ⟨hi, hj⟩ | ⟨hi_eq, hj⟩
    · by_cases hij : i < j
      · rw [Nat.pair, ite_eq_left hij]
        have hjn : j ≤ n := by omega
        have hsq : j * j ≤ n * n := Nat.mul_self_le_mul_self hjn
        omega
      · rw [Nat.pair, ite_eq_right hij]
        have hi1 : i + 1 ≤ n := hi
        have hsq : (i + 1) * (i + 1) ≤ n * n := Nat.mul_self_le_mul_self hi1
        nlinarith
    · subst hi_eq
      have hij : ¬ i < j := by omega
      rw [Nat.pair, ite_eq_right hij]
      omega

namespace CompletedCrossnormTensor

section SingerHelpersNormed

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

private noncomputable def squareBasisVec (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (k : ℕ) : CompletedCrossnormTensor α :=
  tmul α (bE (Nat.unpair k).1) (bF (Nat.unpair k).2)

private noncomputable def squareBasisCoord (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) (k : ℕ) :
    StrongDual 𝕜 (CompletedCrossnormTensor α) :=
  dualPairCLM hα (bE.coord (Nat.unpair k).1) (bF.coord (Nat.unpair k).2)

private noncomputable def squarePartialSumCLM (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) (K : ℕ) :
    CompletedCrossnormTensor α →L[𝕜] CompletedCrossnormTensor α :=
  ∑ k ∈ Finset.range K,
    (squareBasisCoord bE bF hα k).smulRight (squareBasisVec bE bF α k)

private lemma tmul_sum_left (α : Seminorm 𝕜 (E ⊗[𝕜] F)) {ι : Type*} (s : Finset ι)
    (f : ι → E) (y : F) :
    tmul α (∑ i ∈ s, f i) y = ∑ i ∈ s, tmul α (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_tmul, ih, Finset.sum_insert ha]

private lemma tmul_sum_right (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (x : E) {ι : Type*} (s : Finset ι)
    (g : ι → F) :
    tmul α x (∑ j ∈ s, g j) = ∑ j ∈ s, tmul α x (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, tmul_add, ih, Finset.sum_insert ha]

private lemma squareBasis_ortho (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) (k ℓ : ℕ) :
    squareBasisCoord bE bF hα k (squareBasisVec bE bF α ℓ) =
      if k = ℓ then (1 : 𝕜) else 0 := by
  classical
  rw [squareBasisCoord, squareBasisVec, dualPairCLM_tmul, bE.ortho, bF.ortho]
  simp only [Pi.single_apply]
  by_cases hkℓ : k = ℓ
  · subst hkℓ; simp
  · rw [ite_eq_right hkℓ]
    have hne : Nat.unpair k ≠ Nat.unpair ℓ := fun h ↦
      hkℓ (by rw [← Nat.pair_unpair k, ← Nat.pair_unpair ℓ, h])
    by_cases h1 : (Nat.unpair k).1 = (Nat.unpair ℓ).1
    · have h2 : (Nat.unpair k).2 ≠ (Nat.unpair ℓ).2 := fun h2 ↦ hne (Prod.ext h1 h2)
      simp [h1, h2]
    · simp [h1]

private lemma mapCLM_proj_proj (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (huni : CrossnormTensor.IsUniformCrossnorm α) (M N : ℕ) :
    mapCLM huni (bE.proj M) (bF.proj N) =
      ∑ p ∈ Finset.range M ×ˢ Finset.range N,
        (dualPairCLM hα (bE.coord p.1) (bF.coord p.2)).smulRight
          (tmul α (bE p.1) (bF p.2)) := by
  apply continuousLinearMap_ext
  intro x y
  simp only [mapCLM_tmul, SchauderBasis.proj_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, dualPairCLM_tmul, Finset.sum_product]
  rw [tmul_sum_left]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [tmul_sum_right]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_tmul, tmul_smul, smul_smul]

private lemma mapCLM_proj_succSub (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (huni : CrossnormTensor.IsUniformCrossnorm α) (r n : ℕ) :
    mapCLM huni (bE.proj r) (bF.proj (n + 1) - bF.proj n) =
      ∑ p ∈ Finset.range r ×ˢ ({n} : Finset ℕ),
        (dualPairCLM hα (bE.coord p.1) (bF.coord p.2)).smulRight
          (tmul α (bE p.1) (bF p.2)) := by
  rw [mapCLM_sub_right, mapCLM_proj_proj bE bF hα huni, mapCLM_proj_proj bE bF hα huni]
  have hprod : Finset.range r ×ˢ Finset.range (n + 1) =
      Finset.range r ×ˢ Finset.range n ∪ Finset.range r ×ˢ ({n} : Finset ℕ) := by
    rw [Finset.range_add_one, Finset.insert_eq, Finset.union_comm, Finset.product_union]
  have hdisj : Disjoint (Finset.range r ×ˢ Finset.range n)
      (Finset.range r ×ˢ ({n} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hp1 hp2
    omega
  rw [hprod, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma mapCLM_succSub_proj (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (huni : CrossnormTensor.IsUniformCrossnorm α) (n s : ℕ) :
    mapCLM huni (bE.proj (n + 1) - bE.proj n) (bF.proj s) =
      ∑ p ∈ ({n} : Finset ℕ) ×ˢ Finset.range s,
        (dualPairCLM hα (bE.coord p.1) (bF.coord p.2)).smulRight
          (tmul α (bE p.1) (bF p.2)) := by
  rw [mapCLM_sub_left, mapCLM_proj_proj bE bF hα huni, mapCLM_proj_proj bE bF hα huni]
  have hprod : Finset.range (n + 1) ×ˢ Finset.range s =
      Finset.range n ×ˢ Finset.range s ∪ ({n} : Finset ℕ) ×ˢ Finset.range s := by
    rw [Finset.range_add_one, Finset.insert_eq, Finset.union_comm, Finset.union_product]
  have hdisj : Disjoint (Finset.range n ×ˢ Finset.range s)
      (({n} : Finset ℕ) ×ˢ Finset.range s) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hp1 hp2
    omega
  rw [hprod, Finset.sum_union hdisj, add_sub_cancel_left]

private lemma squarePartialSumCLM_eq_sum_image (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) (K : ℕ) :
    squarePartialSumCLM bE bF hα K =
      ∑ p ∈ (Finset.range K).image Nat.unpair,
        (dualPairCLM hα (bE.coord p.1) (bF.coord p.2)).smulRight
          (tmul α (bE p.1) (bF p.2)) := by
  rw [squarePartialSumCLM, Finset.sum_image]
  · rfl
  · intro a _ b _ hab
    rw [← Nat.pair_unpair a, ← Nat.pair_unpair b, hab]

private lemma tmul_proj_mem_span_squareBasisVec (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    (α : Seminorm 𝕜 (E ⊗[𝕜] F)) (n : ℕ) (x : E) (y : F) :
    tmul α (bE.proj n x) (bF.proj n y) ∈
      Submodule.span 𝕜 (Set.range (squareBasisVec bE bF α)) := by
  let S := Submodule.span 𝕜 (Set.range (squareBasisVec bE bF α))
  rw [SchauderBasis.proj_apply, SchauderBasis.proj_apply, tmul_sum_left]
  refine Submodule.sum_mem S fun i _ ↦ ?_
  rw [tmul_sum_right]
  refine Submodule.sum_mem S fun j _ ↦ ?_
  rw [smul_tmul, tmul_smul, smul_smul]
  refine Submodule.smul_mem S _ (Submodule.subset_span ⟨Nat.pair i j, ?_⟩)
  simp [squareBasisVec]

private lemma tendsto_squarePartialSumCLM_on_span (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) :
    ∀ w ∈ (Submodule.span 𝕜 (Set.range (squareBasisVec bE bF α)) :
      Set (CompletedCrossnormTensor α)),
      Tendsto (fun K ↦ squarePartialSumCLM bE bF hα K w) atTop (𝓝 w) := by
  intro w hw
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨ℓ, rfl⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop ℓ] with K hK
    simp only [squarePartialSumCLM, sum_apply,
      ContinuousLinearMap.smulRight_apply, squareBasis_ortho bE bF hα]
    simp [Finset.mem_range.2 hK]
  · simp
  · intro u v _ _ hu hv
    simpa only [map_add] using hu.add hv
  · intro c u _ hu
    simpa only [map_smul] using hu.const_smul c

private lemma tendsto_tmul_proj [CompleteSpace E] (bE : SchauderBasis 𝕜 E)
    (bF : SchauderBasis 𝕜 F) {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (x : E) (y : F) :
    Tendsto (fun n ↦ tmul α (bE.proj n x) (bF.proj n y)) atTop (𝓝 (tmul α x y)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n, ‖tmul α (bE.proj n x) (bF.proj n y) - tmul α x y‖ ≤
      ‖bE.proj n x - x‖ * ‖y‖ +
        (bE.nnNormProjBound : ℝ) * ‖x‖ * ‖bF.proj n y - y‖ := fun n ↦ by
    have hsplit : tmul α (bE.proj n x) (bF.proj n y) - tmul α x y =
        tmul α (bE.proj n x - x) y + tmul α (bE.proj n x) (bF.proj n y - y) := by
      have h1 : tmul α (bE.proj n x - x) y = tmul α (bE.proj n x) y - tmul α x y := by
        rw [sub_eq_add_neg, add_tmul, ← neg_one_smul 𝕜 x, smul_tmul, neg_one_smul,
          ← sub_eq_add_neg]
      have h2 : tmul α (bE.proj n x) (bF.proj n y - y) =
          tmul α (bE.proj n x) (bF.proj n y) - tmul α (bE.proj n x) y := by
        rw [sub_eq_add_neg, tmul_add, ← neg_one_smul 𝕜 y, tmul_smul, neg_one_smul,
          ← sub_eq_add_neg]
      rw [h1, h2]
      abel
    rw [hsplit]
    calc ‖tmul α (bE.proj n x - x) y + tmul α (bE.proj n x) (bF.proj n y - y)‖
        ≤ ‖tmul α (bE.proj n x - x) y‖ + ‖tmul α (bE.proj n x) (bF.proj n y - y)‖ :=
          norm_add_le _ _
      _ = ‖bE.proj n x - x‖ * ‖y‖ + ‖bE.proj n x‖ * ‖bF.proj n y - y‖ := by
          rw [norm_tmul_of_isReasonableCrossnorm hα, norm_tmul_of_isReasonableCrossnorm hα]
      _ ≤ ‖bE.proj n x - x‖ * ‖y‖ +
            ((bE.nnNormProjBound : ℝ) * ‖x‖) * ‖bF.proj n y - y‖ := by
          gcongr
          calc ‖bE.proj n x‖ ≤ ‖bE.proj n‖ * ‖x‖ := (bE.proj n).le_opNorm x
            _ ≤ (bE.nnNormProjBound : ℝ) * ‖x‖ := by
                gcongr
                exact bE.norm_proj_le_nnNormProjBound n
      _ = ‖bE.proj n x - x‖ * ‖y‖ +
            (bE.nnNormProjBound : ℝ) * ‖x‖ * ‖bF.proj n y - y‖ := by ring
  have hlim : Tendsto
      (fun n ↦ ‖bE.proj n x - x‖ * ‖y‖ +
        (bE.nnNormProjBound : ℝ) * ‖x‖ * ‖bF.proj n y - y‖) atTop (𝓝 0) := by
    have hx := tendsto_iff_norm_sub_tendsto_zero.1 (bE.tendsto_proj x)
    have hy := tendsto_iff_norm_sub_tendsto_zero.1 (bF.tendsto_proj y)
    simpa using (hx.mul_const ‖y‖).add (hy.const_mul ((bE.nnNormProjBound : ℝ) * ‖x‖))
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

private lemma dense_span_squareBasisVec [CompleteSpace E] (bE : SchauderBasis 𝕜 E)
    (bF : SchauderBasis 𝕜 F) {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α) :
    Dense (Submodule.span 𝕜 (Set.range (squareBasisVec bE bF α)) :
      Set (CompletedCrossnormTensor α)) := by
  let S := Submodule.span 𝕜 (Set.range (squareBasisVec bE bF α))
  have h_tmul : ∀ (x : E) (y : F), tmul α x y ∈ S.topologicalClosure := fun x y ↦
    mem_closure_of_tendsto (tendsto_tmul_proj bE bF hα x y) <|
      Eventually.of_forall fun n ↦ tmul_proj_mem_span_squareBasisVec bE bF α n x y
  have h_alg : ∀ u : CrossnormTensor α,
      (u : CompletedCrossnormTensor α) ∈ S.topologicalClosure := by
    rintro ⟨u⟩
    induction u with
    | tmul x y =>
      have h := h_tmul x y
      rwa [tmul_def] at h
    | add u v hu hv =>
      rw [CrossnormTensor.mk_add, Completion.coe_add]
      exact S.topologicalClosure.add_mem hu hv
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro w _
  have hsub : Set.range ((↑) : CrossnormTensor α → CompletedCrossnormTensor α) ⊆
      (S.topologicalClosure : Set (CompletedCrossnormTensor α)) := by
    rintro _ ⟨u, rfl⟩
    exact h_alg u
  exact closure_minimal hsub S.isClosed_topologicalClosure (Completion.denseRange_coe w)

end SingerHelpersNormed

section SingerHelpersComplete

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

private lemma norm_squarePartialSumCLM_le (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (huni : CrossnormTensor.IsUniformCrossnorm α) (K : ℕ) :
    ‖squarePartialSumCLM bE bF hα K‖ ≤
      3 * (bE.nnNormProjBound : ℝ) * (bF.nnNormProjBound : ℝ) := by
  set CE : ℝ := (bE.nnNormProjBound : ℝ)
  set CF : ℝ := (bF.nnNormProjBound : ℝ)
  have hCE : ∀ m, ‖bE.proj m‖ ≤ CE := bE.norm_proj_le_nnNormProjBound
  have hCF : ∀ m, ‖bF.proj m‖ ≤ CF := bF.norm_proj_le_nnNormProjBound
  let n := Nat.sqrt K
  have hlo : n * n ≤ K := Nat.sqrt_le K
  have hhi : K ≤ n * n + n + n := Nat.sqrt_le_add K
  rw [squarePartialSumCLM_eq_sum_image]
  by_cases hcase : K - n * n ≤ n
  · set r := K - n * n
    have hK : K = n * n + r := (Nat.add_sub_cancel' hlo).symm
    have hdisj : Disjoint (Finset.range n ×ˢ Finset.range n)
        (Finset.range r ×ˢ ({n} : Finset ℕ)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hp1 hp2
      omega
    rw [hK, image_unpair_range_bottom hcase, Finset.sum_union hdisj,
      ← mapCLM_proj_proj bE bF hα huni, ← mapCLM_proj_succSub bE bF hα huni]
    calc ‖mapCLM huni (bE.proj n) (bF.proj n) +
            mapCLM huni (bE.proj r) (bF.proj (n + 1) - bF.proj n)‖
        ≤ ‖mapCLM huni (bE.proj n) (bF.proj n)‖ +
            ‖mapCLM huni (bE.proj r) (bF.proj (n + 1) - bF.proj n)‖ := norm_add_le _ _
      _ ≤ ‖bE.proj n‖ * ‖bF.proj n‖ + ‖bE.proj r‖ * ‖bF.proj (n + 1) - bF.proj n‖ :=
          add_le_add (norm_mapCLM_le huni _ _) (norm_mapCLM_le huni _ _)
      _ ≤ CE * CF + CE * (CF + CF) := by
          gcongr
          · exact hCE n
          · exact hCF n
          · exact hCE r
          · exact (norm_sub_le _ _).trans (add_le_add (hCF (n + 1)) (hCF n))
      _ = 3 * CE * CF := by ring
  · set s := K - (n * n + n)
    have hK : K = n * n + n + s := by omega
    have hs : s ≤ n + 1 := by omega
    have hdisj : Disjoint (Finset.range n ×ˢ Finset.range (n + 1))
        (({n} : Finset ℕ) ×ˢ Finset.range s) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_singleton] at hp1 hp2
      omega
    rw [hK, image_unpair_range_right hs, Finset.sum_union hdisj,
      ← mapCLM_proj_proj bE bF hα huni, ← mapCLM_succSub_proj bE bF hα huni]
    calc ‖mapCLM huni (bE.proj n) (bF.proj (n + 1)) +
            mapCLM huni (bE.proj (n + 1) - bE.proj n) (bF.proj s)‖
        ≤ ‖mapCLM huni (bE.proj n) (bF.proj (n + 1))‖ +
            ‖mapCLM huni (bE.proj (n + 1) - bE.proj n) (bF.proj s)‖ := norm_add_le _ _
      _ ≤ ‖bE.proj n‖ * ‖bF.proj (n + 1)‖ + ‖bE.proj (n + 1) - bE.proj n‖ * ‖bF.proj s‖ :=
          add_le_add (norm_mapCLM_le huni _ _) (norm_mapCLM_le huni _ _)
      _ ≤ CE * CF + (CE + CE) * CF := by
          gcongr
          · exact hCE n
          · exact hCF (n + 1)
          · exact (norm_sub_le _ _).trans (add_le_add (hCE (n + 1)) (hCE n))
          · exact hCF s
      _ = 3 * CE * CF := by ring

/-- **Singer's Square-Ordering Schauder Basis Theorem** (1970): for Banach spaces `E` and `F` over
`ℝ` or `ℂ` equipped with conditional Schauder bases `bE` and `bF` and any uniform reasonable
crossnorm `α` on `E ⊗[𝕜] F`, the pure tensors `tmul α (bE m_k) (bF n_k)` ordered along Szudzik's
square unpairing `(m_k, n_k) = Nat.unpair k` form a conditional Schauder basis of
`CompletedCrossnormTensor α` with coordinate functionals
`dualPairCLM hα (bE.coord m_k) (bF.coord n_k)`. -/
noncomputable def schauderBasis (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (huni : CrossnormTensor.IsUniformCrossnorm α) :
    SchauderBasis 𝕜 (CompletedCrossnormTensor α) where
  basis := squareBasisVec bE bF α
  coord := squareBasisCoord bE bF hα
  ortho k ℓ := by
    have h := squareBasis_ortho bE bF hα k ℓ
    by_cases hkℓ : k = ℓ
    · simp only [Pi.single_apply, hkℓ, ↓reduceIte] at h ⊢; exact h
    · simp only [Pi.single_apply, hkℓ, ↓reduceIte] at h ⊢; exact h
  expansion u := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    have hlim : Tendsto (fun K ↦ squarePartialSumCLM bE bF hα K u) atTop
        (𝓝 (ContinuousLinearMap.id 𝕜 (CompletedCrossnormTensor α) u)) :=
      ContinuousLinearMap.tendsto_apply_of_dense
        (dense_span_squareBasisVec bE bF hα)
        (Eventually.of_forall (norm_squarePartialSumCLM_le bE bF hα huni))
        (tendsto_squarePartialSumCLM_on_span bE bF hα) u
    exact hlim.congr fun K ↦ by
      simp [squarePartialSumCLM, sum_apply, ContinuousLinearMap.smulRight_apply]

@[simp, grind =]
theorem schauderBasis_apply (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (huni : CrossnormTensor.IsUniformCrossnorm α) (k : ℕ) :
    schauderBasis bE bF hα huni k = tmul α (bE (Nat.unpair k).1) (bF (Nat.unpair k).2) :=
  (rfl)

@[simp, grind =]
theorem schauderBasis_coord (bE : SchauderBasis 𝕜 E) (bF : SchauderBasis 𝕜 F)
    {α : Seminorm 𝕜 (E ⊗[𝕜] F)} (hα : IsReasonableCrossnorm α)
    (huni : CrossnormTensor.IsUniformCrossnorm α) (k : ℕ) :
    (schauderBasis bE bF hα huni).coord k =
      dualPairCLM hα (bE.coord (Nat.unpair k).1) (bF.coord (Nat.unpair k).2) :=
  (rfl)

end SingerHelpersComplete

end CompletedCrossnormTensor

end SingerSquareBasis

/-! ### Existence of a Reasonable Non-Uniform Crossnorm on `EuclideanSpace ℝ (Fin 2)` -/

section NonUniformCrossnormWitness

private abbrev HFin2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def basisFinTwo : Module.Basis (Fin 2 × Fin 2) ℝ (HFin2 ⊗[ℝ] HFin2) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.tensorProduct
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

private def modCrossnormSet (u : HFin2 ⊗[ℝ] HFin2) : Set ℝ :=
  {r : ℝ | ∃ (f g : StrongDual ℝ HFin2), ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧
    r = ∑ i : Fin 2, ∑ j : Fin 2,
      |basisFinTwo.repr u (i, j)| *
        |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
        |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|}

private lemma modCrossnormSet_nonempty (u : HFin2 ⊗[ℝ] HFin2) :
    (modCrossnormSet u).Nonempty :=
  ⟨0, 0, 0, by simp, by simp, by simp⟩

private lemma dual_eval_basisFun_bound (f : StrongDual ℝ HFin2) (i : Fin 2) :
    |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ ‖f‖ := by
  have hb : ‖EuclideanSpace.basisFun (Fin 2) ℝ i‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i
  simpa [Real.norm_eq_abs, hb] using f.le_opNorm (EuclideanSpace.basisFun (Fin 2) ℝ i)

private lemma modCrossnormSet_bddAbove (u : HFin2 ⊗[ℝ] HFin2) :
    BddAbove (modCrossnormSet u) := by
  refine ⟨∑ i : Fin 2, ∑ j : Fin 2, |basisFinTwo.repr u (i, j)|, ?_⟩
  rintro r ⟨f, g, hf, hg, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hfi : |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ 1 :=
    (dual_eval_basisFun_bound f i).trans hf
  have hgj : |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| ≤ 1 :=
    (dual_eval_basisFun_bound g j).trans hg
  calc |basisFinTwo.repr u (i, j)| * |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
        |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|
      ≤ |basisFinTwo.repr u (i, j)| * 1 * 1 := by
        gcongr
    _ = |basisFinTwo.repr u (i, j)| := by ring

private lemma sSup_modCrossnormSet_zero : sSup (modCrossnormSet 0) = 0 := by
  refine le_antisymm (csSup_le (modCrossnormSet_nonempty 0) ?_) ?_
  · rintro r ⟨f, g, -, -, rfl⟩
    simp
  · exact le_csSup (modCrossnormSet_bddAbove 0) ⟨0, 0, by simp, by simp, by simp⟩

private lemma sSup_modCrossnormSet_add_le (u v : HFin2 ⊗[ℝ] HFin2) :
    sSup (modCrossnormSet (u + v)) ≤ sSup (modCrossnormSet u) + sSup (modCrossnormSet v) := by
  refine csSup_le (modCrossnormSet_nonempty (u + v)) ?_
  rintro r ⟨f, g, hf, hg, rfl⟩
  have hle : ∑ i : Fin 2, ∑ j : Fin 2,
        |basisFinTwo.repr (u + v) (i, j)| *
          |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
          |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| ≤
      (∑ i : Fin 2, ∑ j : Fin 2,
        |basisFinTwo.repr u (i, j)| *
          |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
          |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|) +
      (∑ i : Fin 2, ∑ j : Fin 2,
        |basisFinTwo.repr v (i, j)| *
          |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
          |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [map_add, Finsupp.add_apply]
    have htri := abs_add_le (basisFinTwo.repr u (i, j)) (basisFinTwo.repr v (i, j))
    have h1 : 0 ≤ |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
        |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| := by positivity
    calc |basisFinTwo.repr u (i, j) + basisFinTwo.repr v (i, j)| *
          |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
          |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|
        = |basisFinTwo.repr u (i, j) + basisFinTwo.repr v (i, j)| *
            (|f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
              |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|) := by ring
      _ ≤ (|basisFinTwo.repr u (i, j)| + |basisFinTwo.repr v (i, j)|) *
            (|f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
              |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|) := mul_le_mul_of_nonneg_right htri h1
      _ = |basisFinTwo.repr u (i, j)| *
            |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
            |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| +
          |basisFinTwo.repr v (i, j)| *
            |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
            |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| := by ring
  exact hle.trans <| add_le_add
    (le_csSup (modCrossnormSet_bddAbove u) ⟨f, g, hf, hg, rfl⟩)
    (le_csSup (modCrossnormSet_bddAbove v) ⟨f, g, hf, hg, rfl⟩)

private lemma sSup_modCrossnormSet_smul_le (c : ℝ) (u : HFin2 ⊗[ℝ] HFin2) :
    sSup (modCrossnormSet (c • u)) ≤ ‖c‖ * sSup (modCrossnormSet u) := by
  refine csSup_le (modCrossnormSet_nonempty (c • u)) ?_
  rintro r ⟨f, g, hf, hg, rfl⟩
  have heq : ∑ i : Fin 2, ∑ j : Fin 2,
        |basisFinTwo.repr (c • u) (i, j)| *
          |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
          |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| =
      ‖c‖ * ∑ i : Fin 2, ∑ j : Fin 2,
        |basisFinTwo.repr u (i, j)| *
          |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
          |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (modCrossnormSet_bddAbove u) ⟨f, g, hf, hg, rfl⟩) (norm_nonneg c)

/-- The modulus-of-coordinates tensor crossnorm on
`EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)`, defined as the supremum over unit-ball
functionals `‖f‖ ≤ 1`, `‖g‖ ≤ 1` of `∑ i, ∑ j, |λ_{i,j}(u)| * |f(e_i)| * |g(e_j)|`. -/
noncomputable def modCrossnormFinTwo :
    Seminorm ℝ (EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  Seminorm.ofSMulLE (fun u ↦ sSup (modCrossnormSet u))
    sSup_modCrossnormSet_zero sSup_modCrossnormSet_add_le sSup_modCrossnormSet_smul_le

/-- Explicit supremum formula for `PaperLib.TensorProduct.modCrossnormFinTwo`. -/
theorem modCrossnormFinTwo_apply (u : EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)) :
    modCrossnormFinTwo u =
      sSup {r : ℝ | ∃ (f g : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), ‖f‖ ≤ 1 ∧ ‖g‖ ≤ 1 ∧
        r = ∑ i : Fin 2, ∑ j : Fin 2,
          |(((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.tensorProduct
              (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).repr u) (i, j)| *
            |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
            |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|} :=
  (rfl)

private lemma sum_abs_mul_dual_le_norm (x : HFin2) {f : StrongDual ℝ HFin2} (hf : ‖f‖ ≤ 1) :
    ∑ i : Fin 2, |x i| * |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| ≤ ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let v : HFin2 := (InnerProductSpace.toDual ℝ HFin2).symm f
  have hv_norm : ‖v‖ ≤ 1 := by simpa [v] using hf
  have hv_coord : ∀ i : Fin 2, f (b i) = v i := fun i ↦ by
    have hinner : inner ℝ v (b i) = f (b i) := InnerProductSpace.toDual_symm_apply
    rw [← hinner, real_inner_comm, EuclideanSpace.basisFun_inner]
  let w : HFin2 := WithLp.toLp 2 fun i ↦ |x i|
  let z : HFin2 := WithLp.toLp 2 fun i ↦ |v i|
  have hw_norm : ‖w‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg w) (norm_nonneg x), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [w, sq_abs]
  have hz_norm : ‖z‖ = ‖v‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg z) (norm_nonneg v), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp [z, sq_abs]
  have hsum_inner : ∑ i : Fin 2, |x i| * |f (b i)| = inner ℝ w z := by
    rw [Fin.sum_univ_two, hv_coord 0, hv_coord 1, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [w, z, RCLike.inner_apply, conj_trivial]
    ring
  rw [hsum_inner]
  calc inner ℝ w z ≤ |inner ℝ w z| := le_abs_self _
    _ ≤ ‖w‖ * ‖z‖ := abs_real_inner_le_norm w z
    _ = ‖x‖ * ‖v‖ := by rw [hw_norm, hz_norm]
    _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg x)
    _ = ‖x‖ := mul_one _

/-- `modCrossnormFinTwo` is a reasonable crossnorm on
`EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem isReasonableCrossnorm_modCrossnormFinTwo :
    IsReasonableCrossnorm modCrossnormFinTwo := by
  rw [isReasonableCrossnorm_iff]
  constructor
  · intro u
    rw [injectiveSeminorm_le_iff_forall_norm_le_one (apply_nonneg modCrossnormFinTwo u)]
    intro f g hf hg
    rw [← dualPairing_tmul_left]
    have hu_eq : u = ∑ p : Fin 2 × Fin 2, basisFinTwo.repr u p • basisFinTwo p :=
      (basisFinTwo.sum_repr u).symm
    have hpair : dualPairing ℝ HFin2 HFin2 (f ⊗ₜ g) u =
        ∑ i : Fin 2, ∑ j : Fin 2,
          basisFinTwo.repr u (i, j) *
            f (EuclideanSpace.basisFun (Fin 2) ℝ i) *
            g (EuclideanSpace.basisFun (Fin 2) ℝ j) := by
      conv_lhs => rw [hu_eq]
      rw [map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [basisFinTwo, mul_assoc]
    rw [hpair, Real.norm_eq_abs]
    calc |∑ i : Fin 2, ∑ j : Fin 2,
            basisFinTwo.repr u (i, j) *
              f (EuclideanSpace.basisFun (Fin 2) ℝ i) *
              g (EuclideanSpace.basisFun (Fin 2) ℝ j)|
        ≤ ∑ i : Fin 2, |∑ j : Fin 2,
            basisFinTwo.repr u (i, j) *
              f (EuclideanSpace.basisFun (Fin 2) ℝ i) *
              g (EuclideanSpace.basisFun (Fin 2) ℝ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 2, ∑ j : Fin 2,
            |basisFinTwo.repr u (i, j)| *
              |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
              |g (EuclideanSpace.basisFun (Fin 2) ℝ j)| := by
          refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
      _ ≤ modCrossnormFinTwo u :=
          le_csSup (modCrossnormSet_bddAbove u) ⟨f, g, hf, hg, rfl⟩
  · refine le_projectiveSeminorm fun x y ↦ ?_
    refine csSup_le (modCrossnormSet_nonempty (x ⊗ₜ y)) ?_
    rintro r ⟨f, g, hf, hg, rfl⟩
    have hrepr : ∀ i j : Fin 2, basisFinTwo.repr (x ⊗ₜ y) (i, j) = x i * y j := fun i j ↦ by
      simp [basisFinTwo, Module.Basis.tensorProduct_repr_tmul_apply,
        EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, mul_comm]
    have hfact : (∑ i : Fin 2, ∑ j : Fin 2,
          |basisFinTwo.repr (x ⊗ₜ y) (i, j)| *
            |f (EuclideanSpace.basisFun (Fin 2) ℝ i)| *
            |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|) =
        (∑ i : Fin 2, |x i| * |f (EuclideanSpace.basisFun (Fin 2) ℝ i)|) *
          (∑ j : Fin 2, |y j| * |g (EuclideanSpace.basisFun (Fin 2) ℝ j)|) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hrepr i j, abs_mul]
      ring
    rw [hfact]
    exact mul_le_mul (sum_abs_mul_dual_le_norm x hf) (sum_abs_mul_dual_le_norm y hg)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (norm_nonneg x)

/-- The bounded linear operator `U` on `EuclideanSpace ℝ (Fin 2)` given by the $\pi/4$ orthogonal
reflection/rotation `U(e₀) = (1/√2)(e₀ + e₁)` and `U(e₁) = (1/√2)(e₀ - e₁)`. -/
noncomputable def rotPiFourFinTwo :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((1 / √2 : ℝ) •
    (InnerProductSpace.toDual ℝ HFin2
      (EuclideanSpace.basisFun (Fin 2) ℝ 0 + EuclideanSpace.basisFun (Fin 2) ℝ 1))).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) +
  ((1 / √2 : ℝ) •
    (InnerProductSpace.toDual ℝ HFin2
      (EuclideanSpace.basisFun (Fin 2) ℝ 0 - EuclideanSpace.basisFun (Fin 2) ℝ 1))).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℝ 1)

@[grind =]
theorem rotPiFourFinTwo_basis_zero :
    rotPiFourFinTwo (EuclideanSpace.basisFun (Fin 2) ℝ 0) =
      (1 / √2 : ℝ) • (EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h00 : inner ℝ (b 0) (b 0) = 1 :=
    (real_inner_self_eq_norm_sq (b 0)).trans (by rw [b.orthonormal.1 0]; norm_num)
  have h10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
  change ((1 / √2 : ℝ) * InnerProductSpace.toDual ℝ HFin2 (b 0 + b 1) (b 0)) • b 0 +
      ((1 / √2 : ℝ) * InnerProductSpace.toDual ℝ HFin2 (b 0 - b 1) (b 0)) • b 1 =
    (1 / √2 : ℝ) • (b 0 + b 1)
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, inner_sub_left, h00, h10]
  module

@[grind =]
theorem rotPiFourFinTwo_basis_one :
    rotPiFourFinTwo (EuclideanSpace.basisFun (Fin 2) ℝ 1) =
      (1 / √2 : ℝ) • (EuclideanSpace.basisFun (Fin 2) ℝ 0 -
        EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have h11 : inner ℝ (b 1) (b 1) = 1 :=
    (real_inner_self_eq_norm_sq (b 1)).trans (by rw [b.orthonormal.1 1]; norm_num)
  change ((1 / √2 : ℝ) * InnerProductSpace.toDual ℝ HFin2 (b 0 + b 1) (b 1)) • b 0 +
      ((1 / √2 : ℝ) * InnerProductSpace.toDual ℝ HFin2 (b 0 - b 1) (b 1)) • b 1 =
    (1 / √2 : ℝ) • (b 0 - b 1)
  rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
    inner_add_left, inner_sub_left, h01, h11]
  module

private lemma norm_rotPiFourFinTwo_apply (x : HFin2) : ‖rotPiFourFinTwo x‖ = ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hx : x = x 0 • b 0 + x 1 • b 1 := by
    have hsum := (b.sum_repr x).symm
    rw [Fin.sum_univ_two] at hsum
    simpa [b, EuclideanSpace.basisFun_repr] using hsum
  have hUx : rotPiFourFinTwo x =
      ((x 0 + x 1) / √2) • b 0 + ((x 0 - x 1) / √2) • b 1 := by
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul, rotPiFourFinTwo_basis_zero, rotPiFourFinTwo_basis_one]
    module
  have h00 : inner ℝ (b 0) (b 0) = 1 :=
    (real_inner_self_eq_norm_sq (b 0)).trans (by rw [b.orthonormal.1 0]; norm_num)
  have h11 : inner ℝ (b 1) (b 1) = 1 :=
    (real_inner_self_eq_norm_sq (b 1)).trans (by rw [b.orthonormal.1 1]; norm_num)
  have h01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
  have h10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, hUx,
    inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, h00, h11, h01, h10, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [conj_trivial, mul_one, mul_zero, add_zero, zero_add]
  have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  field_simp
  rw [hsq2]
  ring

/-- The orthogonal operator `rotPiFourFinTwo` has operator norm `1`. -/
@[simp, grind =]
theorem norm_rotPiFourFinTwo : ‖rotPiFourFinTwo‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [norm_rotPiFourFinTwo_apply, one_mul]
  · have h1 := ContinuousLinearMap.unit_le_opNorm rotPiFourFinTwo
      (EuclideanSpace.basisFun (Fin 2) ℝ 0)
      (by rw [(EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0])
    rwa [norm_rotPiFourFinTwo_apply,
      (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0] at h1

/-- On `maxEntangledFinTwo = e₀ ⊗ₜ e₀ + e₁ ⊗ₜ e₁`, `modCrossnormFinTwo` evaluates to `1`. -/
@[simp, grind =]
theorem modCrossnormFinTwo_maxEntangledFinTwo :
    modCrossnormFinTwo maxEntangledFinTwo = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = b 0 :=
    (EuclideanSpace.basisFun_apply (Fin 2) ℝ (0 : Fin 2)).symm
  have hb1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = b 1 :=
    (EuclideanSpace.basisFun_apply (Fin 2) ℝ (1 : Fin 2)).symm
  have hu : maxEntangledFinTwo = basisFinTwo (0, 0) + basisFinTwo (1, 1) := by
    rw [maxEntangledFinTwo_def, hb0, hb1]
    simp [basisFinTwo, b]
  refine le_antisymm ?_ ?_
  · refine csSup_le (modCrossnormSet_nonempty maxEntangledFinTwo) ?_
    rintro r ⟨f, g, hf, hg, rfl⟩
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2,
          |basisFinTwo.repr maxEntangledFinTwo (i, j)| * |f (b i)| * |g (b j)| =
        |f (b 0)| * |g (b 0)| + |f (b 1)| * |g (b 1)| := by
      rw [hu]
      simp [Fin.sum_univ_two]
    rw [hsum]
    let v : HFin2 := (InnerProductSpace.toDual ℝ HFin2).symm f
    let w : HFin2 := (InnerProductSpace.toDual ℝ HFin2).symm g
    have hv_norm : ‖v‖ ≤ 1 := by simpa [v] using hf
    have hw_norm : ‖w‖ ≤ 1 := by simpa [w] using hg
    have hv : ∀ i : Fin 2, f (b i) = v i := fun i ↦ by
      have hinner : inner ℝ v (b i) = f (b i) := InnerProductSpace.toDual_symm_apply
      rw [← hinner, real_inner_comm, EuclideanSpace.basisFun_inner]
    have hw : ∀ i : Fin 2, g (b i) = w i := fun i ↦ by
      have hinner : inner ℝ w (b i) = g (b i) := InnerProductSpace.toDual_symm_apply
      rw [← hinner, real_inner_comm, EuclideanSpace.basisFun_inner]
    let va : HFin2 := WithLp.toLp 2 fun i ↦ |v i|
    let wa : HFin2 := WithLp.toLp 2 fun i ↦ |w i|
    have hva : ‖va‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg va) (norm_nonneg v), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [va, sq_abs]
    have hwa : ‖wa‖ = ‖w‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg wa) (norm_nonneg w), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp [wa, sq_abs]
    have hinner : |f (b 0)| * |g (b 0)| + |f (b 1)| * |g (b 1)| = inner ℝ va wa := by
      rw [hv 0, hv 1, hw 0, hw 1, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [va, wa, RCLike.inner_apply, conj_trivial]
      ring
    rw [hinner]
    calc inner ℝ va wa ≤ |inner ℝ va wa| := le_abs_self _
      _ ≤ ‖va‖ * ‖wa‖ := abs_real_inner_le_norm va wa
      _ = ‖v‖ * ‖w‖ := by rw [hva, hwa]
      _ ≤ 1 * 1 := mul_le_mul hv_norm hw_norm (norm_nonneg w) zero_le_one
      _ = 1 := mul_one 1
  · calc (1 : ℝ) = injectiveSeminorm ℝ HFin2 HFin2 maxEntangledFinTwo :=
          injectiveSeminorm_maxEntangledFinTwo.symm
      _ ≤ modCrossnormFinTwo maxEntangledFinTwo :=
          isReasonableCrossnorm_modCrossnormFinTwo.injectiveSeminorm_le maxEntangledFinTwo

/-- Applying `rotPiFourFinTwo ⊗ id` to `maxEntangledFinTwo` yields `modCrossnormFinTwo` value
`√2`. -/
@[grind =]
theorem modCrossnormFinTwo_map_rotPiFourFinTwo_maxEntangledFinTwo :
    modCrossnormFinTwo
      (TensorProduct.map rotPiFourFinTwo.toLinearMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).toLinearMap
        maxEntangledFinTwo) = √2 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hb0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = b 0 :=
    (EuclideanSpace.basisFun_apply (Fin 2) ℝ (0 : Fin 2)).symm
  have hb1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = b 1 :=
    (EuclideanSpace.basisFun_apply (Fin 2) ℝ (1 : Fin 2)).symm
  set w₀ : HFin2 ⊗[ℝ] HFin2 :=
    TensorProduct.map rotPiFourFinTwo.toLinearMap
      (ContinuousLinearMap.id ℝ HFin2).toLinearMap maxEntangledFinTwo
  have hw₀ : w₀ = (1 / √2 : ℝ) •
      (basisFinTwo (0, 0) + basisFinTwo (1, 0) + basisFinTwo (0, 1) - basisFinTwo (1, 1)) := by
    dsimp only [w₀]
    rw [maxEntangledFinTwo_def, hb0, hb1, map_add, map_tmul, map_tmul]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply, b,
      rotPiFourFinTwo_basis_zero, rotPiFourFinTwo_basis_one]
    simp only [basisFinTwo, Module.Basis.tensorProduct_apply, OrthonormalBasis.coe_toBasis]
    rw [smul_tmul, smul_tmul, add_tmul, sub_tmul, tmul_smul, tmul_smul, tmul_smul, tmul_smul]
    module
  have habs : ∀ i j : Fin 2, |basisFinTwo.repr w₀ (i, j)| = 1 / √2 := fun i j ↦ by
    rw [hw₀, map_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / √2)]
    fin_cases i <;> fin_cases j <;> simp
  refine le_antisymm ?_ ?_
  · refine csSup_le (modCrossnormSet_nonempty w₀) ?_
    rintro r ⟨f, g, hf, hg, rfl⟩
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2,
          |basisFinTwo.repr w₀ (i, j)| * |f (b i)| * |g (b j)| =
        (1 / √2) * ((|f (b 0)| + |f (b 1)|) * (|g (b 0)| + |g (b 1)|)) := by
      simp only [habs, Fin.sum_univ_two]
      ring
    rw [hsum]
    have hf_sum : |f (b 0)| + |f (b 1)| ≤ √2 := by
      let v : HFin2 := (InnerProductSpace.toDual ℝ HFin2).symm f
      have hv_norm : ‖v‖ ≤ 1 := by simpa [v] using hf
      have hv : ∀ i : Fin 2, f (b i) = v i := fun i ↦ by
        have hinner : inner ℝ v (b i) = f (b i) := InnerProductSpace.toDual_symm_apply
        rw [← hinner, real_inner_comm, EuclideanSpace.basisFun_inner]
      let va : HFin2 := WithLp.toLp 2 fun i ↦ |v i|
      let ones : HFin2 := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
      have hva : ‖va‖ = ‖v‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg va) (norm_nonneg v), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        simp [va, sq_abs]
      have hones : ‖ones‖ = √2 := by
        have hsq : ‖ones‖ ^ 2 = 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [ones]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg ones), hsq]
      have hinner : |f (b 0)| + |f (b 1)| = inner ℝ va ones := by
        rw [hv 0, hv 1, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [va, ones, RCLike.inner_apply, conj_trivial]
        ring
      rw [hinner]
      calc inner ℝ va ones ≤ |inner ℝ va ones| := le_abs_self _
        _ ≤ ‖va‖ * ‖ones‖ := abs_real_inner_le_norm va ones
        _ = ‖v‖ * √2 := by rw [hva, hones]
        _ ≤ 1 * √2 := mul_le_mul_of_nonneg_right hv_norm (Real.sqrt_nonneg 2)
        _ = √2 := one_mul _
    have hg_sum : |g (b 0)| + |g (b 1)| ≤ √2 := by
      let w : HFin2 := (InnerProductSpace.toDual ℝ HFin2).symm g
      have hw_norm : ‖w‖ ≤ 1 := by simpa [w] using hg
      have hw : ∀ i : Fin 2, g (b i) = w i := fun i ↦ by
        have hinner : inner ℝ w (b i) = g (b i) := InnerProductSpace.toDual_symm_apply
        rw [← hinner, real_inner_comm, EuclideanSpace.basisFun_inner]
      let wa : HFin2 := WithLp.toLp 2 fun i ↦ |w i|
      let ones : HFin2 := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
      have hwa : ‖wa‖ = ‖w‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg wa) (norm_nonneg w), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        simp [wa, sq_abs]
      have hones : ‖ones‖ = √2 := by
        have hsq : ‖ones‖ ^ 2 = 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [ones]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg ones), hsq]
      have hinner : |g (b 0)| + |g (b 1)| = inner ℝ wa ones := by
        rw [hw 0, hw 1, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [wa, ones, RCLike.inner_apply, conj_trivial]
        ring
      rw [hinner]
      calc inner ℝ wa ones ≤ |inner ℝ wa ones| := le_abs_self _
        _ ≤ ‖wa‖ * ‖ones‖ := abs_real_inner_le_norm wa ones
        _ = ‖w‖ * √2 := by rw [hwa, hones]
        _ ≤ 1 * √2 := mul_le_mul_of_nonneg_right hw_norm (Real.sqrt_nonneg 2)
        _ = √2 := one_mul _
    have hprod : (|f (b 0)| + |f (b 1)|) * (|g (b 0)| + |g (b 1)|) ≤ √2 * √2 :=
      mul_le_mul hf_sum hg_sum (by positivity) (Real.sqrt_nonneg 2)
    calc (1 / √2) * ((|f (b 0)| + |f (b 1)|) * (|g (b 0)| + |g (b 1)|))
        ≤ (1 / √2) * (√2 * √2) := mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = √2 := by field_simp
  · let f₀ : StrongDual ℝ HFin2 :=
      InnerProductSpace.toDual ℝ HFin2 ((1 / √2 : ℝ) • (b 0 + b 1))
    have hf₀_norm : ‖f₀‖ ≤ 1 := by
      rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / √2)]
      have hb_norm : ‖b 0 + b 1‖ = √2 := by
        have hsq : ‖b 0 + b 1‖ ^ 2 = 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          simp [b, EuclideanSpace.basisFun_apply]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg (b 0 + b 1)), hsq]
      rw [hb_norm]
      simp
    have hf₀_eval : ∀ i : Fin 2, f₀ (b i) = 1 / √2 := fun i ↦ by
      have h01 : inner ℝ (b 0) (b 1) = 0 := b.orthonormal.2 (by decide)
      have h10 : inner ℝ (b 1) (b 0) = 0 := b.orthonormal.2 (by decide)
      change InnerProductSpace.toDual ℝ HFin2 ((1 / √2 : ℝ) • (b 0 + b 1)) (b i) = 1 / √2
      rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, inner_add_left, conj_trivial]
      fin_cases i <;> simp [h01, h10]
    have hmem := le_csSup (modCrossnormSet_bddAbove w₀) ⟨f₀, f₀, hf₀_norm, hf₀_norm, rfl⟩
    have hval : (∑ i : Fin 2, ∑ j : Fin 2,
          |basisFinTwo.repr w₀ (i, j)| * |f₀ (b i)| * |f₀ (b j)|) = √2 := by
      simp only [habs, hf₀_eval, abs_of_pos (by positivity : (0 : ℝ) < 1 / √2), Fin.sum_univ_two]
      have hsq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
      have h4 : (√2 : ℝ) ^ 4 = ((√2 : ℝ) ^ 2) ^ 2 := by ring
      field_simp
      rw [h4, hsq2]
      norm_num
    exact hval.ge.trans hmem

/-- **Existence of a reasonable non-uniform crossnorm**: `modCrossnormFinTwo` on
`EuclideanSpace ℝ (Fin 2) ⊗[ℝ] EuclideanSpace ℝ (Fin 2)` is a reasonable crossnorm, yet fails
`CrossnormTensor.IsUniformCrossnorm`. -/
theorem not_isUniformCrossnorm_modCrossnormFinTwo :
    ¬ CrossnormTensor.IsUniformCrossnorm modCrossnormFinTwo := by
  intro huni
  have hbound := CrossnormTensor.isUniformCrossnorm_iff.1 huni rotPiFourFinTwo
    (ContinuousLinearMap.id ℝ HFin2) maxEntangledFinTwo
  rw [modCrossnormFinTwo_map_rotPiFourFinTwo_maxEntangledFinTwo, norm_rotPiFourFinTwo,
    modCrossnormFinTwo_maxEntangledFinTwo, one_mul, mul_one] at hbound
  have hid : ‖ContinuousLinearMap.id ℝ HFin2‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hle : √2 ≤ 1 := hbound.trans hid
  have hsq : (√2 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := sq_le_sq₀ (Real.sqrt_nonneg 2) zero_le_one |>.2 hle
  rw [Real.sq_sqrt (by positivity)] at hsq
  norm_num at hsq

end NonUniformCrossnormWitness

end PaperLib.TensorProduct
