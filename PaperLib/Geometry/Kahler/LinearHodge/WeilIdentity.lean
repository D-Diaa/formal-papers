module

public import PaperLib.Geometry.Kahler.LinearHodge.AdaptedLefschetzAction

import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis

/-!
# The Weil Operator and Weil's Hodge Star Identity

Builds on `AdaptedLefschetzAction`, `HermitianAdaptedBasis`, and `HardLefschetz` to establish
the Weil operator and Weil's Hodge star identity on a finite-dimensional Kähler vector space
`(V, g, ω, J)`.

All results are proved under standard Lean axioms.

## Main declarations

- `Geometry.Kahler.LinearHodge.weilOperator`, `weilOperator_def`, `weilOperator_apply_of_mem`,
  `weilOperator_kahlerConj`, `weilOperator_lefschetzPow`,
  `bidegreeProjection_mem_primitiveSubspace`, `weilOperator_mem_primitiveSubspace`:
  Weil operator `C_K = ∑ p, i^{p - q} π^{p, q}`, conjugation/Lefschetz equivariance, and
  primitivity preservation.
- `Geometry.Kahler.LinearHodge.weil_hodgeStar_primitive`,
  `weil_hodgeStar_primitive_eq_weilOperator`, `weil_barHodgeStar_primitive`:
  Weil's Hodge star identity on primitive `(p, q)`-forms and operator forms on `P^k`.
- `Geometry.Kahler.LinearHodge.stdKahlerVectorSpace_weil_witness`:
  non-degenerate witness on `stdKahlerVectorSpace 2` (`ℝ⁴`).
-/

public section

noncomputable section

open Module exteriorPower TauCeti
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace RealInnerProductSpace
  TensorProduct WithLp

namespace Geometry.Kahler.LinearHodge

/-! ### 1. Weil Operator -/

section WeilOperator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The Weil operator `C_K : ⋀^k →L[ℂ] ⋀^k` acting by `i^{p - q}` on `(p, q)`-forms. -/
def weilOperator (K : KahlerVectorSpace V) (k : ℕ) :
    ExteriorComplexSpace V k →L[ℂ] ExteriorComplexSpace V k :=
  ∑ p : Fin (k + 1),
    (Complex.I ^ ((p.val : ℤ) - ((k - p.val : ℕ) : ℤ))) •
      bidegreeProjection K k p.val (k - p.val)

theorem weilOperator_def (K : KahlerVectorSpace V) (k : ℕ) :
    weilOperator K k =
      ∑ p : Fin (k + 1),
        (Complex.I ^ ((p.val : ℤ) - ((k - p.val : ℕ) : ℤ))) •
          bidegreeProjection K k p.val (k - p.val) := by rfl

/-- On `(p, q)`-forms with `p + q = k`, `weilOperator` acts by `i^{p - q}`. -/
theorem weilOperator_apply_of_mem (K : KahlerVectorSpace V) {k p q : ℕ} (hpq : p + q = k)
    {z : ExteriorComplexSpace V k} (hz : z ∈ bidegreeSubspace K k p q) :
    weilOperator K k z = Complex.I ^ ((p : ℤ) - (q : ℤ)) • z := by
  rw [weilOperator_def, sum_apply,
    Finset.sum_eq_single (⟨p, by omega⟩ : Fin (k + 1))]
  · have hq : k - p = q := by omega
    rw [smul_apply, hq, bidegreeProjection_apply_of_mem K hz]
  · intro r _ hrp
    have hne : (r.val, k - r.val) ≠ (p, q) := fun h ↦ hrp (Fin.ext (congrArg Prod.fst h))
    have hz0 : bidegreeProjection K k r.val (k - r.val) z = 0 := by
      rw [bidegreeProjection_def]
      exact (Submodule.starProjection_apply_eq_zero_iff _).mpr fun x hx ↦
        (bidegreeSubspace_orthogonal K k hne).inner_eq hx hz
    rw [smul_apply, hz0, smul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma bidegree_decomp_sum (K : KahlerVectorSpace V) (k : ℕ)
    (α : ExteriorComplexSpace V k) :
    ∑ p : Fin (k + 1), bidegreeProjection K k p.val (k - p.val) α = α := by
  have hsum := (bidegreeDecomposition_exterior K k).2.2.1
  simpa only [sum_apply, ContinuousLinearMap.coe_id', id_eq] using
    DFunLike.congr_fun hsum α

/-- `weilOperator` commutes with coefficient conjugation `kahlerConj`. -/
theorem weilOperator_kahlerConj (K : KahlerVectorSpace V) (k : ℕ)
    (α : ExteriorComplexSpace V k) :
    weilOperator K k (kahlerConj V k α) = kahlerConj V k (weilOperator K k α) := by
  conv_lhs => rw [← bidegree_decomp_sum K k α]
  conv_rhs => rw [← bidegree_decomp_sum K k α]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmem : bidegreeProjection K k p.val (k - p.val) α ∈
      bidegreeSubspace K k p.val (k - p.val) :=
    Submodule.starProjection_apply_mem _ _
  have hconj : kahlerConj V k (bidegreeProjection K k p.val (k - p.val) α) ∈
      bidegreeSubspace K k (k - p.val) p.val :=
    (kahlerConj_mem_bidegreeSubspace_iff K _).mpr hmem
  have hpq1 : (k - p.val) + p.val = k := by have := p.isLt; omega
  have hpq2 : p.val + (k - p.val) = k := by have := p.isLt; omega
  rw [weilOperator_apply_of_mem K hpq1 hconj, weilOperator_apply_of_mem K hpq2 hmem, map_smulₛₗ]
  congr 1
  have hI : starRingEnd ℂ Complex.I = Complex.I⁻¹ := by simp [Complex.inv_I]
  rw [map_zpow₀, hI, inv_zpow, ← zpow_neg]; congr 1; omega

/-- `weilOperator` commutes with iterated Lefschetz powers `lefschetzPow`. -/
theorem weilOperator_lefschetzPow (K : KahlerVectorSpace V) (k r : ℕ)
    (α : ExteriorComplexSpace V k) :
    lefschetzPow K k r (weilOperator K k α) =
      weilOperator K (k + 2 * r) (lefschetzPow K k r α) := by
  conv_lhs => rw [← bidegree_decomp_sum K k α]
  conv_rhs => rw [← bidegree_decomp_sum K k α]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hmem : bidegreeProjection K k p.val (k - p.val) α ∈
      bidegreeSubspace K k p.val (k - p.val) :=
    Submodule.starProjection_apply_mem _ _
  have hmemL : lefschetzPow K k r (bidegreeProjection K k p.val (k - p.val) α) ∈
      bidegreeSubspace K (k + 2 * r) (p.val + r) (k - p.val + r) :=
    lefschetzPow_mem_bidegreeSubspace K r hmem
  have hpq1 : p.val + (k - p.val) = k := by have := p.isLt; omega
  have hpq2 : (p.val + r) + (k - p.val + r) = k + 2 * r := by have := p.isLt; omega
  rw [weilOperator_apply_of_mem K hpq1 hmem, map_smul, weilOperator_apply_of_mem K hpq2 hmemL]
  congr 1; congr 1; omega

/-- Bidegree projections preserve the primitive subspace `primitiveSubspace K k`. -/
theorem bidegreeProjection_mem_primitiveSubspace (K : KahlerVectorSpace V) {k p q : ℕ}
    {α : ExteriorComplexSpace V k} (hα : α ∈ primitiveSubspace K k) :
    bidegreeProjection K k p q α ∈ primitiveSubspace K k := by
  match k with
  | 0 => rw [primitiveSubspace_zero]; trivial
  | 1 => rw [primitiveSubspace_one]; trivial
  | m + 2 =>
    rw [mem_primitiveSubspace_add_two_iff] at hα ⊢
    by_cases hpq : p + q = m + 2
    · let v := lambdaMap K m (bidegreeProjection K (m + 2) p q α)
      have hv_mem : v ∈ bidegreeSubspace K m (p - 1) (q - 1) :=
        lambdaMap_mem_bidegreeSubspace K (Submodule.starProjection_apply_mem _ _)
      by_cases hpq0 : p = 0 ∨ q = 0
      · rw [bidegreeSubspace_def, bidegreeSubmodule_eq_bot K (by omega), Submodule.map_bot,
          Submodule.mem_bot] at hv_mem
        exact hv_mem
      · refine inner_self_eq_zero (𝕜 := ℂ).mp ?_
        have hsum0 : ∑ j : Fin (m + 3),
            lambdaMap K m (bidegreeProjection K (m + 2) j.val (m + 2 - j.val) α) = 0 := by
          rw [← map_sum, bidegree_decomp_sum K (m + 2) α, hα]
        have h0 := congrArg (⟪v, ·⟫_ℂ) hsum0
        rw [inner_zero_right, inner_sum] at h0
        have hsingle : ∑ j : Fin (m + 3),
            ⟪v, lambdaMap K m (bidegreeProjection K (m + 2) j.val (m + 2 - j.val) α)⟫_ℂ =
              ⟪v, v⟫_ℂ := by
          rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (m + 3))]
          · have hqeq : m + 2 - p = q := by omega
            rw [hqeq]
          · intro j _ hjp
            have hjmem : lambdaMap K m (bidegreeProjection K (m + 2) j.val (m + 2 - j.val) α) ∈
                bidegreeSubspace K m (j.val - 1) (m + 2 - j.val - 1) :=
              lambdaMap_mem_bidegreeSubspace K (Submodule.starProjection_apply_mem _ _)
            by_cases hj0 : j.val = 0 ∨ j.val = m + 2
            · rw [bidegreeSubspace_def, bidegreeSubmodule_eq_bot K (by omega), Submodule.map_bot,
                Submodule.mem_bot] at hjmem
              rw [hjmem, inner_zero_right]
            · have hne : (p - 1, q - 1) ≠ (j.val - 1, m + 2 - j.val - 1) := by
                intro h; apply hjp
                have hfeq : p - 1 = j.val - 1 := congrArg Prod.fst h
                have hpj : j.val = p := by omega
                exact Fin.ext hpj
              exact (bidegreeSubspace_orthogonal K m hne).inner_eq hv_mem hjmem
          · intro h; exact False.elim (h (Finset.mem_univ _))
        exact hsingle.symm.trans h0
    · have hmem : bidegreeProjection K (m + 2) p q α ∈ bidegreeSubspace K (m + 2) p q :=
        Submodule.starProjection_apply_mem _ _
      have hbot : bidegreeSubspace K (m + 2) p q = ⊥ := by
        rw [bidegreeSubspace_def, bidegreeSubmodule_eq_bot K hpq, Submodule.map_bot]
      rw [hbot, Submodule.mem_bot] at hmem; rw [hmem, map_zero]

/-- `weilOperator` preserves the primitive subspace `primitiveSubspace K k`. -/
theorem weilOperator_mem_primitiveSubspace (K : KahlerVectorSpace V) {k : ℕ}
    {α : ExteriorComplexSpace V k} (hα : α ∈ primitiveSubspace K k) :
    weilOperator K k α ∈ primitiveSubspace K k := by
  rw [weilOperator_def, sum_apply]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
  exact bidegreeProjection_mem_primitiveSubspace K hα

end WeilOperator

/-! ### 2. Weil's Identity on Primitive Forms -/

section WeilIdentity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private lemma sum_powersetCard_compl_eq_of_sum_insert_eq_zero {α : Type*} [DecidableEq α]
    (R : Finset α) (m : ℕ) (c : Finset α → ℂ)
    (hprim : ∀ M' ∈ R.powersetCard (m - 1), ∑ x ∈ R \ M', c (insert x M') = 0)
    (T : Finset α) (hTR : T ⊆ R) (hTcard : T.card + m = R.card) :
    ∑ M ∈ T.powersetCard m, c M = (-1 : ℂ) ^ m * c (R \ T) := by
  cases m with
  | zero =>
    have hTeq : T = R := Finset.eq_of_subset_of_card_le hTR (by omega)
    subst hTeq; simp
  | succ m₀ =>
    let f : Finset α → ℂ := fun J ↦ ∑ M ∈ (R.powersetCard (m₀ + 1)).filter (J ⊆ ·), c M
    have hf0 : ∀ (t : ℕ) (J : Finset α), J ⊆ R → J.card + t = m₀ → f J = 0 := by
      intro t; induction t with
      | zero =>
        intro J hJR hcard
        have hfilt : (R.powersetCard (m₀ + 1)).filter (J ⊆ ·) =
            (R \ J).image (fun x ↦ insert x J) := by
          ext M; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image,
            Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hMR, hMc⟩, hJM⟩
            obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset hJM]; omega)
            rw [Finset.mem_sdiff] at hx
            exact ⟨x, ⟨hMR hx.1, hx.2⟩, Finset.eq_of_subset_of_card_le
              (Finset.insert_subset_iff.mpr ⟨hx.1, hJM⟩)
              (by rw [Finset.card_insert_of_notMem hx.2]; omega)⟩
          · rintro ⟨x, ⟨hxR, hxJ⟩, rfl⟩
            exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hxR, hJR⟩,
              by rw [Finset.card_insert_of_notMem hxJ]; omega⟩, Finset.subset_insert x J⟩
        have hinj : Set.InjOn (fun x ↦ insert x J) ((R \ J : Finset α) : Set α) := by
          intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_sdiff] at hx hy
          have hxy' : insert x J = insert y J := hxy
          have hxins : x ∈ insert y J := by rw [← hxy']; exact Finset.mem_insert_self x J
          rcases Finset.mem_insert.mp hxins with rfl | h
          · rfl
          · exact False.elim (hx.2 h)
        dsimp only [f]; rw [hfilt, Finset.sum_image hinj]
        exact hprim J (Finset.mem_powersetCard.mpr ⟨hJR, by simpa using hcard⟩)
      | succ t ih =>
        intro J hJR hcard
        have hstep : ∑ x ∈ R \ J, f (insert x J) = ((m₀ + 1 - J.card : ℕ) : ℂ) * f J := by
          have hrew : ∀ x ∈ R \ J,
              (∑ M ∈ (R.powersetCard (m₀ + 1)).filter (insert x J ⊆ ·), c M) =
                ∑ M ∈ (R.powersetCard (m₀ + 1)).filter (J ⊆ ·),
                  if x ∈ M then c M else 0 := fun x _ ↦ by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr (by ext M; simp [Finset.insert_subset_iff]; tauto) fun _ _ ↦ rfl
          rw [Finset.sum_congr rfl fun x hx ↦ hrew x hx, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun M hM ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_powersetCard] at hM
          rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
            show (R \ J) ∩ M = M \ J by ext y; simp; tauto,
            Finset.card_sdiff_of_subset hM.2, hM.1.2]
        have hzero : ∑ x ∈ R \ J, f (insert x J) = 0 := Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_sdiff] at hx
          exact ih (insert x J) (Finset.insert_subset_iff.mpr ⟨hx.1, hJR⟩)
            (by rw [Finset.card_insert_of_notMem hx.2]; omega)
        rw [hzero] at hstep
        exact (mul_eq_zero.mp hstep.symm).resolve_left
          (by exact_mod_cast (by omega : m₀ + 1 - J.card ≠ 0))
    let U := R \ T
    have hUR : U ⊆ R := Finset.sdiff_subset
    have hUcard : U.card = m₀ + 1 := by rw [Finset.card_sdiff_of_subset hTR]; omega
    have hRU : R \ U = T := by
      ext x; simp only [U, Finset.mem_sdiff]
      exact ⟨fun ⟨hxR, hnot⟩ ↦ by_contra fun hxT ↦ hnot ⟨hxR, hxT⟩,
        fun hxT ↦ ⟨hTR hxT, fun ⟨_, hnot⟩ ↦ hnot hxT⟩⟩
    have hLHS : ∑ J ∈ U.powerset, (-1 : ℂ) ^ J.card * f J = (-1 : ℂ) ^ (m₀ + 1) * c U := by
      rw [Finset.sum_eq_single U]
      · have hfilt : (R.powersetCard (m₀ + 1)).filter (U ⊆ ·) = {U} := by
          ext M; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_singleton]
          refine ⟨fun ⟨⟨_, hMc⟩, hUM⟩ ↦ (Finset.eq_of_subset_of_card_le hUM (by omega)).symm, ?_⟩
          rintro rfl; exact ⟨⟨hUR, hUcard⟩, Finset.Subset.rfl⟩
        simp [f, hfilt, hUcard]
      · intro J hJU hJne
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hJU, hJne⟩)
        rw [hf0 (m₀ - J.card) J ((Finset.mem_powerset.mp hJU).trans hUR) (by omega), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_powerset.mpr Finset.Subset.rfl))
    have hRHS : ∑ J ∈ U.powerset, (-1 : ℂ) ^ J.card * f J =
        ∑ M ∈ T.powersetCard (m₀ + 1), c M := by
      simp_rw [f, Finset.mul_sum]
      have h1 (J : Finset α) :
          ∑ M ∈ (R.powersetCard (m₀ + 1)).filter (J ⊆ ·), (-1 : ℂ) ^ J.card * c M =
            ∑ M ∈ R.powersetCard (m₀ + 1), if J ⊆ M then (-1 : ℂ) ^ J.card * c M else 0 := by
        rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl fun J _ ↦ h1 J, Finset.sum_comm]
      have hpow (M : Finset α) :
          ∑ J ∈ U.powerset, (if J ⊆ M then (-1 : ℂ) ^ J.card * c M else 0) =
            if Disjoint M U then c M else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_mul,
          show U.powerset.filter (· ⊆ M) = (M ∩ U).powerset by ext J; simp; tauto]
        have hbin := Finset.sum_pow_mul_eq_add_pow (-1 : ℂ) 1 (M ∩ U)
        simp only [one_pow, mul_one, neg_add_cancel] at hbin
        rw [hbin]
        by_cases hd : Disjoint M U
        · have hinter : M ∩ U = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hd
          simp [hinter, hd]
        · have hne : (M ∩ U).card ≠ 0 := by
            rwa [ne_eq, Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
          simp [hne, hd]
      rw [Finset.sum_congr rfl fun M _ ↦ hpow M, ← Finset.sum_filter]
      refine Finset.sum_congr (by
        ext M; simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨hMR, hMc⟩, hd⟩ ↦ ⟨hRU ▸ Finset.subset_sdiff.mpr ⟨hMR, hd⟩, hMc⟩,
          fun ⟨hMT, hMc⟩ ↦ ⟨⟨hMT.trans hTR, hMc⟩,
            Finset.disjoint_left.mpr fun x hx hxt ↦ (Finset.mem_sdiff.mp hxt).2 (hMT hx)⟩⟩)
        fun _ _ ↦ rfl
    exact hRHS.symm.trans hLHS

private def makeSet {n : ℕ} (E O M : Finset (Fin n)) : Finset (Fin (2 * n)) :=
  pairedFinset M ∪ (E.image fun a ↦ ⟨2 * a.val, by omega⟩) ∪
    (O.image fun a ↦ ⟨2 * a.val + 1, by omega⟩)

private lemma mem_makeSet_even {n : ℕ} {E O M : Finset (Fin n)} (a : Fin n) :
    (⟨2 * a.val, by omega⟩ : Fin (2 * n)) ∈ makeSet E O M ↔ a ∈ M ∨ a ∈ E := by
  simp only [makeSet, Finset.mem_union, pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Fin.ext_iff]
  constructor
  · rintro ((⟨c, hc, hce⟩ | ⟨c, hc, hce⟩) | ⟨c, _, hco⟩)
    · rcases hce with hce | hce
      · have hca : c = a := Fin.ext (by omega)
        exact Or.inl (hca ▸ hc)
      · exact False.elim (by omega)
    · have hca : c = a := Fin.ext (by omega)
      exact Or.inr (hca ▸ hc)
    · exact False.elim (by omega)
  · rintro (ha | ha)
    · exact Or.inl (Or.inl ⟨a, ha, Or.inl rfl⟩)
    · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)

private lemma mem_makeSet_odd {n : ℕ} {E O M : Finset (Fin n)} (a : Fin n) :
    (⟨2 * a.val + 1, by omega⟩ : Fin (2 * n)) ∈ makeSet E O M ↔ a ∈ M ∨ a ∈ O := by
  simp only [makeSet, Finset.mem_union, pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Fin.ext_iff]
  constructor
  · rintro ((⟨c, hc, hce⟩ | ⟨c, _, hce⟩) | ⟨c, hc, hco⟩)
    · rcases hce with hce | hce
      · exact False.elim (by omega)
      · have hca : c = a := Fin.ext (by omega)
        exact Or.inl (hca ▸ hc)
    · exact False.elim (by omega)
    · have hca : c = a := Fin.ext (by omega)
      exact Or.inr (hca ▸ hc)
  · rintro (ha | ha)
    · exact Or.inl (Or.inl ⟨a, ha, Or.inr rfl⟩)
    · exact Or.inr ⟨a, ha, rfl⟩

private lemma card_makeSet {n : ℕ} {E O M : Finset (Fin n)}
    (hME : Disjoint M E) (hMO : Disjoint M O) :
    (makeSet E O M).card = 2 * M.card + E.card + O.card := by
  have h1 : Disjoint (pairedFinset M) (E.image fun a : Fin n ↦ (⟨2 * a.val, by omega⟩ :
      Fin (2 * n))) := by
    rw [Finset.disjoint_left]; intro r hrM hrE
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hrE
    rcases Finset.mem_biUnion.mp (pairedFinset_def M ▸ hrM) with ⟨c, hc, hc2⟩
    rcases Finset.mem_insert.mp hc2 with h | h
    · have hcval : 2 * a.val = 2 * c.val := by simpa using congrArg Fin.val h
      have hca : c = a := Fin.ext (by omega)
      exact (Finset.disjoint_left.mp hME) (hca ▸ hc) ha
    · rw [Finset.mem_singleton] at h
      have hcval : 2 * a.val = 2 * c.val + 1 := by simpa using congrArg Fin.val h
      omega
  have h2 : Disjoint (pairedFinset M ∪ E.image fun a : Fin n ↦ (⟨2 * a.val, by omega⟩ :
      Fin (2 * n))) (O.image fun a : Fin n ↦ (⟨2 * a.val + 1, by omega⟩ : Fin (2 * n))) := by
    rw [Finset.disjoint_left]; intro r hr1 hrO
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hrO
    rcases Finset.mem_union.mp hr1 with hrM | hrE
    · rcases Finset.mem_biUnion.mp (pairedFinset_def M ▸ hrM) with ⟨c, hc, hc2⟩
      rcases Finset.mem_insert.mp hc2 with h | h
      · have hcval : 2 * a.val + 1 = 2 * c.val := by simpa using congrArg Fin.val h
        omega
      · rw [Finset.mem_singleton] at h
        have hcval : 2 * a.val + 1 = 2 * c.val + 1 := by simpa using congrArg Fin.val h
        have hca : c = a := Fin.ext (by omega)
        exact (Finset.disjoint_left.mp hMO) (hca ▸ hc) ha
    · obtain ⟨c, _, hcE⟩ := Finset.mem_image.mp hrE
      have hcval : 2 * c.val = 2 * a.val + 1 := by simpa using congrArg Fin.val hcE
      omega
  have hinjE : Function.Injective (fun a : Fin n ↦ (⟨2 * a.val, by omega⟩ : Fin (2 * n))) :=
    fun a c h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hinjO : Function.Injective (fun a : Fin n ↦ (⟨2 * a.val + 1, by omega⟩ : Fin (2 * n))) :=
    fun a c h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  rw [makeSet, Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1,
    card_pairedFinset, Finset.card_image_of_injective _ hinjE,
    Finset.card_image_of_injective _ hinjO]

private lemma card_filter_even_makeSet {n : ℕ} {E O M : Finset (Fin n)} (hME : Disjoint M E) :
    ((makeSet E O M).filter fun r ↦ Even r.val).card = M.card + E.card := by
  let f : Fin n → Fin (2 * n) := fun a ↦ ⟨2 * a.val, by omega⟩
  have hfinj : Function.Injective f := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
  have himg : (makeSet E O M).filter (fun r ↦ Even r.val) = (M ∪ E).image f := by
    ext r; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨hr, ⟨a, ha⟩⟩
      have hrlt := r.isLt
      let a' : Fin n := ⟨a, by omega⟩
      have hreq : r = f a' := Fin.ext (by dsimp [f, a']; omega)
      rw [hreq] at hr
      exact ⟨a', (mem_makeSet_even a').mp hr, hreq.symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(mem_makeSet_even a).mpr ha, ⟨a.val, by dsimp [f]; omega⟩⟩
  rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_union_of_disjoint hME]

private lemma card_filter_odd_makeSet {n : ℕ} {E O M : Finset (Fin n)} (hMO : Disjoint M O) :
    ((makeSet E O M).filter fun r ↦ ¬ Even r.val).card = M.card + O.card := by
  let g : Fin n → Fin (2 * n) := fun a ↦ ⟨2 * a.val + 1, by omega⟩
  have hginj : Function.Injective g := fun a c h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have himg : (makeSet E O M).filter (fun r ↦ ¬ Even r.val) = (M ∪ O).image g := by
    ext r; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨hr, hnev⟩
      rcases Nat.even_or_odd r.val with h | ⟨a, ha⟩
      · exact False.elim (hnev h)
      · have hrlt := r.isLt
        let a' : Fin n := ⟨a, by omega⟩
        have hreq : r = g a' := Fin.ext (by dsimp [g, a']; omega)
        rw [hreq] at hr
        exact ⟨a', (mem_makeSet_odd a').mp hr, hreq.symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(mem_makeSet_odd a).mpr ha, by rintro ⟨c, hc⟩; dsimp [g] at hc; omega⟩
  rw [himg, Finset.card_image_of_injective _ hginj, Finset.card_union_of_disjoint hMO]

private lemma adapted_sets_partition {n : ℕ} (w : Finset (Fin (2 * n))) :
    (adaptedBothSet w).card + (adaptedEvenOnly w).card + (adaptedOddOnly w).card +
        (adaptedNoneSet w).card = n ∧
      w.card = 2 * (adaptedBothSet w).card + (adaptedEvenOnly w).card +
        (adaptedOddOnly w).card := by
  have hw : w = makeSet (adaptedEvenOnly w) (adaptedOddOnly w) (adaptedBothSet w) := by
    ext r
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hrlt := r.isLt; let a' : Fin n := ⟨a, by omega⟩
      have hreq : r = ⟨2 * a'.val, by omega⟩ := Fin.ext (by dsimp [a']; omega)
      rw [hreq, mem_makeSet_even]
      simp only [mem_adaptedBothSet, mem_adaptedEvenOnly]
      tauto
    · have hrlt := r.isLt; let a' : Fin n := ⟨a, by omega⟩
      have hreq : r = ⟨2 * a'.val + 1, by omega⟩ := Fin.ext (by dsimp [a']; omega)
      rw [hreq, mem_makeSet_odd]
      simp only [mem_adaptedBothSet, mem_adaptedOddOnly]
      tauto
  have hEO : Disjoint (adaptedEvenOnly w) (adaptedOddOnly w) :=
    Finset.disjoint_left.mpr fun a hE hO ↦
      ((mem_adaptedOddOnly w a).mp hO).1 ((mem_adaptedEvenOnly w a).mp hE).1
  have hBE : Disjoint (adaptedBothSet w) (adaptedEvenOnly w) :=
    Finset.disjoint_left.mpr fun a hB hE ↦
      ((mem_adaptedEvenOnly w a).mp hE).2 ((mem_adaptedBothSet w a).mp hB).2
  have hBO : Disjoint (adaptedBothSet w) (adaptedOddOnly w) :=
    Finset.disjoint_left.mpr fun a hB hO ↦
      ((mem_adaptedOddOnly w a).mp hO).1 ((mem_adaptedBothSet w a).mp hB).1
  have hU : adaptedBothSet w ∪ adaptedEvenOnly w ∪ adaptedOddOnly w ∪ adaptedNoneSet w =
      Finset.univ := by
    ext a; simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_adaptedBothSet,
      mem_adaptedEvenOnly, mem_adaptedOddOnly, mem_adaptedNoneSet]
    tauto
  have hN1 : Disjoint (adaptedBothSet w ∪ adaptedEvenOnly w ∪ adaptedOddOnly w)
      (adaptedNoneSet w) := by
    rw [Finset.disjoint_left]; intro a ha hN
    have hNa := (mem_adaptedNoneSet w a).mp hN
    simp only [Finset.mem_union] at ha
    rcases ha with (h | h) | h
    · exact hNa.1 ((mem_adaptedBothSet w a).mp h).1
    · exact hNa.1 ((mem_adaptedEvenOnly w a).mp h).1
    · exact hNa.2 ((mem_adaptedOddOnly w a).mp h).2
  have hpart : (adaptedBothSet w).card + (adaptedEvenOnly w).card + (adaptedOddOnly w).card +
      (adaptedNoneSet w).card = n := by
    have := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hN1,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBO, hEO⟩),
      Finset.card_union_of_disjoint hBE, Finset.card_fin] at this
    exact this
  have hcard : w.card = 2 * (adaptedBothSet w).card + (adaptedEvenOnly w).card +
      (adaptedOddOnly w).card := by
    conv_lhs => rw [hw]
    exact card_makeSet hBE hBO
  exact ⟨hpart, hcard⟩

private lemma mem_pairedFinset_even {n : ℕ} {T : Finset (Fin n)} (a : Fin n) :
    (⟨2 * a.val, by omega⟩ : Fin (2 * n)) ∈ pairedFinset T ↔ a ∈ T := by
  simp only [pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  constructor
  · rintro ⟨c, hc, hce | hce⟩
    · have hca : c = a := Fin.ext (by omega)
      exact hca ▸ hc
    · omega
  · exact fun ha ↦ ⟨a, ha, Or.inl rfl⟩

private lemma mem_pairedFinset_odd {n : ℕ} {T : Finset (Fin n)} (a : Fin n) :
    (⟨2 * a.val + 1, by omega⟩ : Fin (2 * n)) ∈ pairedFinset T ↔ a ∈ T := by
  simp only [pairedFinset_def, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  constructor
  · rintro ⟨c, hc, hce | hce⟩
    · omega
    · have hca : c = a := Fin.ext (by omega)
      exact hca ▸ hc
  · exact fun ha ↦ ⟨a, ha, Or.inr rfl⟩

private lemma compl_union_pairedFinset_eq {n : ℕ} (w : Finset (Fin (2 * n)))
    (T : Finset (Fin n)) (hT : T ⊆ adaptedNoneSet w) :
    Finset.univ \ (w ∪ pairedFinset T) =
      makeSet (adaptedOddOnly w) (adaptedEvenOnly w) (adaptedNoneSet w \ T) := by
  ext r
  rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hrlt := r.isLt; let a' : Fin n := ⟨a, by omega⟩
    have hreq : r = ⟨2 * a'.val, by omega⟩ := Fin.ext (by dsimp [a']; omega)
    rw [hreq, Finset.mem_sdiff, Finset.mem_union, mem_pairedFinset_even, mem_makeSet_even,
      Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, not_or, mem_adaptedNoneSet, mem_adaptedOddOnly]
    constructor
    · rintro ⟨hn0, haT⟩
      by_cases h1 : (⟨2 * a'.val + 1, by omega⟩ : Fin (2 * n)) ∈ w
      · exact Or.inr ⟨hn0, h1⟩
      · exact Or.inl ⟨⟨hn0, h1⟩, haT⟩
    · rintro (⟨⟨hn0, _⟩, haT⟩ | ⟨hn0, h1⟩)
      · exact ⟨hn0, haT⟩
      · exact ⟨hn0, fun haT ↦ ((mem_adaptedNoneSet w a').mp (hT haT)).2 h1⟩
  · have hrlt := r.isLt; let a' : Fin n := ⟨a, by omega⟩
    have hreq : r = ⟨2 * a'.val + 1, by omega⟩ := Fin.ext (by dsimp [a']; omega)
    rw [hreq, Finset.mem_sdiff, Finset.mem_union, mem_pairedFinset_odd, mem_makeSet_odd,
      Finset.mem_sdiff]
    simp only [Finset.mem_univ, true_and, not_or, mem_adaptedNoneSet, mem_adaptedEvenOnly]
    constructor
    · rintro ⟨hn1, haT⟩
      by_cases h0 : (⟨2 * a'.val, by omega⟩ : Fin (2 * n)) ∈ w
      · exact Or.inr ⟨h0, hn1⟩
      · exact Or.inl ⟨⟨h0, hn1⟩, haT⟩
    · rintro (⟨⟨_, hn1⟩, haT⟩ | ⟨h0, hn1⟩)
      · exact ⟨hn1, haT⟩
      · exact ⟨hn1, fun haT ↦ ((mem_adaptedNoneSet w a').mp (hT haT)).1 h0⟩

private lemma neg_one_pow_sub_eq_add (a b : ℕ) (hba : b ≤ a) :
    (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ (a + b) := by
  have h1 : (-1 : ℂ) ^ (a - b) * (-1 : ℂ) ^ b = (-1 : ℂ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hba]
  have h2 : (-1 : ℂ) ^ (a + b) * (-1 : ℂ) ^ b = (-1 : ℂ) ^ a := by
    rw [← pow_add, show a + b + b = a + 2 * b by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  exact mul_right_cancel₀ (pow_ne_zero b (by norm_num)) (h1.trans h2.symm)

private lemma neg_one_pow_add_two_mul (a b : ℕ) : (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

private lemma neg_one_pow_choose_two_add_two_mul (s m : ℕ) :
    (-1 : ℂ) ^ ((s + 2 * m) * (s + 2 * m - 1) / 2) = (-1 : ℂ) ^ (s * (s - 1) / 2 + m) := by
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show s + 2 * (m + 1) = (s + 2 * m) + 1 + 1 by omega,
      Nat.choose_succ_succ (s + 2 * m + 1) 1, Nat.choose_succ_succ (s + 2 * m) 1,
      show Nat.succ 1 = 2 from rfl, Nat.choose_succ_succ (s + 2 * m) 0, Nat.choose_zero_right,
      Nat.choose_one_right,
      show 1 + (s + 2 * m) + (s + 2 * m + (s + 2 * m).choose 2) =
        ((s + 2 * m).choose 2 + 1) + 2 * (s + 2 * m) by omega,
      neg_one_pow_add_two_mul, pow_add, ih, ← pow_add, Nat.add_assoc]

private lemma neg_one_pow_adaptedFinsetInv_step_aux {n : ℕ} (v : Finset (Fin (2 * n)))
    (m : ℕ) (hm : m + 1 ≤ n) :
    let um := v.filter fun r ↦ r.val < 2 * m
    let um1 := v.filter fun r ↦ r.val < 2 * (m + 1)
    let U2m := Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * m
    let cm := U2m \ um
    let cm1 := (Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * (m + 1)) \ um1
    let r0 : Fin (2 * n) := ⟨2 * m, by omega⟩
    let r1 : Fin (2 * n) := ⟨2 * m + 1, by omega⟩
    let tu : Finset (Fin (2 * n)) :=
      (if r0 ∈ v then {r0} else ∅) ∪ (if r1 ∈ v then {r1} else ∅)
    let tc : Finset (Fin (2 * n)) :=
      (if r0 ∉ v then {r0} else ∅) ∪ (if r1 ∉ v then {r1} else ∅)
    cm.card = 2 * m - um.card ∧ um.card ≤ 2 * m ∧ um1.card = um.card + tu.card ∧
      adaptedFinsetInv um1 cm1 =
        adaptedFinsetInv um cm + tu.card * cm.card + adaptedFinsetInv tu tc := by
  intro um um1 U2m cm cm1 r0 r1 tu tc
  have hr0val : r0.val = 2 * m := rfl
  have hr1val : r1.val = 2 * m + 1 := rfl
  have hU2m_card : U2m.card = 2 * m := by
    let g : Fin (2 * m) → Fin (2 * n) := fun i ↦ ⟨i.val, by omega⟩
    have hginj : Function.Injective g := fun i j hij ↦
      Fin.ext (by have := congrArg Fin.val hij; dsimp [g] at this; exact this)
    have himg : Finset.univ.image g = U2m := by
      ext r; simp only [U2m, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨i, hi⟩ ↦ by subst hi; exact i.isLt,
        fun hlt ↦ ⟨⟨r.val, hlt⟩, Fin.ext rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective _ hginj, Finset.card_fin]
  have hum_sub : um ⊆ U2m := fun r hr ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
  have hcm_card : cm.card = 2 * m - um.card := by
    rw [Finset.card_sdiff_of_subset hum_sub, hU2m_card]
  have hum_le : um.card ≤ 2 * m := by
    simpa only [hU2m_card] using Finset.card_le_card hum_sub
  have hum1 : um1 = um ∪ tu := by
    ext r; simp only [um1, um, tu, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hrv, hrlt⟩
      by_cases hlt : r.val < 2 * m
      · exact Or.inl ⟨hrv, hlt⟩
      · right
        rcases (show r.val = 2 * m ∨ r.val = 2 * m + 1 by omega) with h | h
        · have : r = r0 := Fin.ext (hr0val.symm ▸ h); subst this; simp [hrv]
        · have : r = r1 := Fin.ext (hr1val.symm ▸ h); subst this; simp [hrv]
    · rintro (⟨hrv, hlt⟩ | hr)
      · exact ⟨hrv, by omega⟩
      · rcases hr with h | h <;>
          (split_ifs at h with hv <;>
            simp only [Finset.notMem_empty, Finset.mem_singleton] at h)
        · exact ⟨h ▸ hv, by rw [h, hr0val]; omega⟩
        · exact ⟨h ▸ hv, by rw [h, hr1val]; omega⟩
  have hcm1 : cm1 = cm ∪ tc := by
    ext r; simp only [cm1, cm, U2m, tc, um1, um, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hrlt, hnv⟩
      by_cases hlt : r.val < 2 * m
      · exact Or.inl ⟨hlt, fun ⟨hv, _⟩ ↦ hnv ⟨hv, by omega⟩⟩
      · right
        have hnrv : r ∉ v := fun hv ↦ hnv ⟨hv, hrlt⟩
        rcases (show r.val = 2 * m ∨ r.val = 2 * m + 1 by omega) with h | h
        · have : r = r0 := Fin.ext (hr0val.symm ▸ h); subst this; simp [hnrv]
        · have : r = r1 := Fin.ext (hr1val.symm ▸ h); subst this; simp [hnrv]
    · rintro (⟨hlt, hnv⟩ | hr)
      · exact ⟨by omega, fun ⟨hv, _⟩ ↦ hnv ⟨hv, hlt⟩⟩
      · rcases hr with h | h <;>
          (split_ifs at h with hnv <;>
            simp only [Finset.notMem_empty, Finset.mem_singleton] at h)
        · exact ⟨by rw [h, hr0val]; omega, fun ⟨hv, _⟩ ↦ hnv (h ▸ hv)⟩
        · exact ⟨by rw [h, hr1val]; omega, fun ⟨hv, _⟩ ↦ hnv (h ▸ hv)⟩
  have hdisj_u : Disjoint um tu := Finset.disjoint_left.mpr fun r hru hrt ↦ by
    have hlt : r.val < 2 * m := (Finset.mem_filter.mp hru).2
    rcases Finset.mem_union.mp hrt with h | h <;>
      (split_ifs at h <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at h) <;>
      [rw [h, hr0val] at hlt; rw [h, hr1val] at hlt] <;> omega
  have hdisj_c : Disjoint cm tc := Finset.disjoint_left.mpr fun r hrc hrt ↦ by
    have hlt : r.val < 2 * m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hrc).1).2
    rcases Finset.mem_union.mp hrt with h | h <;>
      (split_ifs at h <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at h) <;>
      [rw [h, hr0val] at hlt; rw [h, hr1val] at hlt] <;> omega
  have hcm_lt : ∀ y ∈ cm, ∀ x ∈ tu ∪ tc, y < x := fun y hy x hx ↦ by
    have hylt : y.val < 2 * m := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have hxge : 2 * m ≤ x.val := by
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hx with h | h <;>
        (split_ifs at h <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at h) <;>
        [rw [h, hr0val]; rw [h, hr1val]; rw [h, hr0val]; rw [h, hr1val]] <;> omega
    exact Fin.mk_lt_mk.mpr (by omega)
  have hum_lt : ∀ x ∈ um, ∀ y ∈ tc, ¬ y < x := fun x hx y hy hlt ↦ by
    have hxlt : x.val < 2 * m := (Finset.mem_filter.mp hx).2
    have hyge : 2 * m ≤ y.val := by
      rcases Finset.mem_union.mp hy with h | h <;>
        (split_ifs at h <;> simp only [Finset.notMem_empty, Finset.mem_singleton] at h)
      · exact le_of_eq (by rw [h, hr0val])
      · rw [h, hr1val]; omega
    exact absurd (Fin.mk_lt_mk.mp hlt) (by omega)
  refine ⟨hcm_card, hum_le, ?_, ?_⟩
  · rw [hum1, Finset.card_union_of_disjoint hdisj_u]
  · simp only [adaptedFinsetInv_def]
    rw [hum1, Finset.sum_union hdisj_u, hcm1]
    have h1 : ∑ r ∈ um, (Finset.filter (· < r) (cm ∪ tc)).card =
        ∑ r ∈ um, (cm.filter (· < r)).card := by
      refine Finset.sum_congr rfl fun r hr ↦ congrArg Finset.card ?_
      ext y; simp only [Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hy, hyr⟩ ↦ ⟨hy.elim id (fun hyt ↦ absurd hyr (hum_lt r hr y hyt)), hyr⟩,
        fun ⟨hyc, hyr⟩ ↦ ⟨Or.inl hyc, hyr⟩⟩
    have h2 : ∑ r ∈ tu, (Finset.filter (· < r) (cm ∪ tc)).card =
        tu.card * cm.card + ∑ r ∈ tu, (tc.filter (· < r)).card := by
      have heq : ∀ r ∈ tu, (Finset.filter (· < r) (cm ∪ tc)).card =
          cm.card + (tc.filter (· < r)).card := fun r hr ↦ by
        rw [Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj_c.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        congr 1
        rw [Finset.filter_true_of_mem fun y hy ↦ hcm_lt y hy r (Finset.mem_union_left _ hr)]
      rw [Finset.sum_congr rfl heq, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    rw [h1, h2]; ring

private lemma neg_one_pow_adaptedFinsetInv_step {n : ℕ} (v : Finset (Fin (2 * n)))
    (m : ℕ) (hm : m + 1 ≤ n)
    (ih_card : (-1 : ℂ) ^ (v.filter fun r ↦ r.val < 2 * m).card =
      (-1 : ℂ) ^ ((adaptedEvenOnly v ∪ adaptedOddOnly v).filter fun a ↦ a.val < m).card)
    (ih_inv : (-1 : ℂ) ^ adaptedFinsetInv (v.filter fun r ↦ r.val < 2 * m)
        ((Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * m) \
          (v.filter fun r ↦ r.val < 2 * m)) =
      (-1 : ℂ) ^ (((adaptedOddOnly v).filter fun a ↦ a.val < m).card +
        ((adaptedEvenOnly v ∪ adaptedOddOnly v).filter fun a ↦ a.val < m).card.choose 2)) :
    (-1 : ℂ) ^ (v.filter fun r ↦ r.val < 2 * (m + 1)).card =
      (-1 : ℂ) ^ ((adaptedEvenOnly v ∪ adaptedOddOnly v).filter fun a ↦ a.val < m + 1).card ∧
    (-1 : ℂ) ^ adaptedFinsetInv (v.filter fun r ↦ r.val < 2 * (m + 1))
        ((Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * (m + 1)) \
          (v.filter fun r ↦ r.val < 2 * (m + 1))) =
      (-1 : ℂ) ^ (((adaptedOddOnly v).filter fun a ↦ a.val < m + 1).card +
        ((adaptedEvenOnly v ∪ adaptedOddOnly v).filter fun a ↦ a.val < m + 1).card.choose 2) := by
  let S₁ := adaptedEvenOnly v ∪ adaptedOddOnly v
  let um := v.filter fun r ↦ r.val < 2 * m
  let um1 := v.filter fun r ↦ r.val < 2 * (m + 1)
  let U2m := Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * m
  let cm := U2m \ um
  let cm1 := (Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * (m + 1)) \ um1
  let r0 : Fin (2 * n) := ⟨2 * m, by omega⟩
  let r1 : Fin (2 * n) := ⟨2 * m + 1, by omega⟩
  let a : Fin n := ⟨m, by omega⟩
  let tu : Finset (Fin (2 * n)) :=
    (if r0 ∈ v then {r0} else ∅) ∪ (if r1 ∈ v then {r1} else ∅)
  let tc : Finset (Fin (2 * n)) :=
    (if r0 ∉ v then {r0} else ∅) ∪ (if r1 ∉ v then {r1} else ∅)
  have hr0val : r0.val = 2 * m := rfl
  have hr1val : r1.val = 2 * m + 1 := rfl
  have haval : a.val = m := rfl
  obtain ⟨hcm_card, hum_le, hum1_card, hinv_split⟩ := neg_one_pow_adaptedFinsetInv_step_aux v m hm
  have filter_lt_succ : ∀ F : Finset (Fin n),
      (F.filter fun c ↦ c.val < m + 1) =
        (F.filter fun c ↦ c.val < m) ∪ (if a ∈ F then {a} else ∅) := fun F ↦ by
    ext c; simp only [Finset.mem_filter, Finset.mem_union]
    by_cases haF : a ∈ F
    · simp only [haF, ↓reduceIte, Finset.mem_singleton]
      refine ⟨fun ⟨hc1, hc2⟩ ↦ ?_, ?_⟩
      · by_cases hca : c = a
        · exact Or.inr hca
        · exact Or.inl ⟨hc1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2)
            (fun hcm ↦ hca (Fin.ext (haval ▸ hcm)))⟩
      · rintro (⟨hc1, hc2⟩ | rfl)
        · exact ⟨hc1, by omega⟩
        · exact ⟨haF, by rw [haval]; omega⟩
    · simp only [haF, ↓reduceIte, Finset.notMem_empty, or_false]
      refine ⟨fun ⟨hc1, hc2⟩ ↦ ⟨hc1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc2) ?_⟩,
        fun ⟨hc1, hc2⟩ ↦ ⟨hc1, by omega⟩⟩
      intro hcm; have hca : c = a := Fin.ext (hcm.trans haval.symm); exact haF (hca ▸ hc1)
  have filter_lt_disj : ∀ F : Finset (Fin n),
      Disjoint (F.filter fun c ↦ c.val < m) (if a ∈ F then {a} else ∅) := fun F ↦ by
    by_cases haF : a ∈ F <;> simp [haF, haval]
  have hS1_card : (S₁.filter fun c ↦ c.val < m + 1).card =
      (S₁.filter fun c ↦ c.val < m).card + (if a ∈ S₁ then 1 else 0) := by
    rw [filter_lt_succ S₁, Finset.card_union_of_disjoint (filter_lt_disj S₁)]
    split_ifs <;> simp
  have hO_card : ((adaptedOddOnly v).filter fun c ↦ c.val < m + 1).card =
      ((adaptedOddOnly v).filter fun c ↦ c.val < m).card +
        (if a ∈ adaptedOddOnly v then 1 else 0) := by
    rw [filter_lt_succ (adaptedOddOnly v),
      Finset.card_union_of_disjoint (filter_lt_disj (adaptedOddOnly v))]
    split_ifs <;> simp
  have hne01 : r0 ≠ r1 := by simp [Fin.ext_iff, hr0val, hr1val]
  have haS1_iff : a ∈ S₁ ↔ ((r0 ∈ v ∧ r1 ∉ v) ∨ (r0 ∉ v ∧ r1 ∈ v)) := by
    simp only [S₁, Finset.mem_union, mem_adaptedEvenOnly, mem_adaptedOddOnly, r0, r1, haval]
  have haO_iff : a ∈ adaptedOddOnly v ↔ (r0 ∉ v ∧ r1 ∈ v) := by
    simp only [mem_adaptedOddOnly, r0, r1, haval]
  change (-1 : ℂ) ^ um1.card = (-1 : ℂ) ^ (S₁.filter fun c ↦ c.val < m + 1).card ∧
    (-1 : ℂ) ^ adaptedFinsetInv um1 cm1 = _
  change (-1 : ℂ) ^ adaptedFinsetInv (v.filter fun r ↦ r.val < 2 * m)
      ((Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * m) \
        (v.filter fun r ↦ r.val < 2 * m)) =
    (-1 : ℂ) ^ (((adaptedOddOnly v).filter fun c ↦ c.val < m).card +
      (S₁.filter fun c ↦ c.val < m).card.choose 2) at ih_inv
  change (-1 : ℂ) ^ (v.filter fun r ↦ r.val < 2 * m).card =
    (-1 : ℂ) ^ (S₁.filter fun c ↦ c.val < m).card at ih_card
  by_cases hr0 : r0 ∈ v <;> by_cases hr1 : r1 ∈ v
  · have htu : tu = {r0, r1} := by simp [tu, hr0, hr1]
    have htc : tc = ∅ := by simp [tc, hr0, hr1]
    have haS1 : a ∉ S₁ := fun h ↦ by
      rcases haS1_iff.mp h with ⟨_, hn⟩ | ⟨hn, _⟩
      · exact hn hr1
      · exact hn hr0
    have haO : a ∉ adaptedOddOnly v := fun h ↦ (haO_iff.mp h).1 hr0
    have htuc : tu.card = 2 := by rw [htu, Finset.card_pair hne01]
    have hinv_tu : adaptedFinsetInv tu tc = 0 := by simp [adaptedFinsetInv_def, htc]
    constructor
    · rw [hum1_card, htuc, hS1_card]; simp only [haS1, ↓reduceIte, Nat.add_zero, pow_add,
        neg_one_sq, mul_one]; exact ih_card
    · rw [hinv_split, htuc, hinv_tu, Nat.add_zero, neg_one_pow_add_two_mul, ih_inv, hO_card,
        hS1_card]; simp only [haO, haS1, ↓reduceIte, Nat.add_zero]
  · have htu : tu = {r0} := by simp [tu, hr0, hr1]
    have htc : tc = {r1} := by simp [tc, hr0, hr1]
    have haS1 : a ∈ S₁ := haS1_iff.mpr (Or.inl ⟨hr0, hr1⟩)
    have haO : a ∉ adaptedOddOnly v := fun h ↦ (haO_iff.mp h).1 hr0
    have htuc : tu.card = 1 := by simp [htu]
    have hinv_tu : adaptedFinsetInv tu tc = 0 := by
      have hr10 : ¬ r1 < r0 := not_lt.mpr (Fin.mk_le_mk.mpr (by omega))
      simp only [adaptedFinsetInv_def, htu, htc, Finset.sum_singleton, Finset.filter_singleton,
        hr10, ↓reduceIte, Finset.card_empty]
    constructor
    · rw [hum1_card, htuc, hS1_card]; simp only [haS1, ↓reduceIte, pow_add, ih_card]
    · rw [hinv_split, htuc, hinv_tu, Nat.add_zero, one_mul, pow_add, ih_inv, hcm_card,
        neg_one_pow_sub_eq_add (2 * m) _ hum_le, add_comm (2 * m),
        neg_one_pow_add_two_mul, ih_card, hO_card, hS1_card]
      simp only [haO, haS1, ↓reduceIte, Nat.add_zero, Nat.choose_succ_succ, Nat.choose_one_right,
        pow_add]
      rw [show Nat.succ 1 = 2 from rfl]; ring
  · have htu : tu = {r1} := by simp [tu, hr0, hr1]
    have htc : tc = {r0} := by simp [tc, hr0, hr1]
    have haS1 : a ∈ S₁ := haS1_iff.mpr (Or.inr ⟨hr0, hr1⟩)
    have haO : a ∈ adaptedOddOnly v := haO_iff.mpr ⟨hr0, hr1⟩
    have htuc : tu.card = 1 := by simp [htu]
    have hinv_tu : adaptedFinsetInv tu tc = 1 := by
      have hr01 : r0 < r1 := Fin.mk_lt_mk.mpr (by omega)
      simp only [adaptedFinsetInv_def, htu, htc, Finset.sum_singleton, Finset.filter_singleton,
        hr01, ↓reduceIte, Finset.card_singleton]
    constructor
    · rw [hum1_card, htuc, hS1_card]; simp only [haS1, ↓reduceIte, pow_add, ih_card]
    · rw [hinv_split, htuc, hinv_tu, one_mul, pow_add, pow_add, ih_inv, hcm_card,
        neg_one_pow_sub_eq_add (2 * m) _ hum_le, add_comm (2 * m),
        neg_one_pow_add_two_mul, ih_card, hO_card, hS1_card]
      simp only [haO, haS1, ↓reduceIte, Nat.choose_succ_succ, Nat.choose_one_right]
      rw [show Nat.succ 1 = 2 from rfl]; ring
  · have htu : tu = ∅ := by simp [tu, hr0, hr1]
    have htuc : tu.card = 0 := by rw [htu, Finset.card_empty]
    have hinv_tu : adaptedFinsetInv tu tc = 0 := by rw [htu]; simp [adaptedFinsetInv_def]
    have haS1 : a ∉ S₁ := fun h ↦ by
      rcases haS1_iff.mp h with ⟨h0, _⟩ | ⟨_, h1⟩
      · exact hr0 h0
      · exact hr1 h1
    have haO : a ∉ adaptedOddOnly v := fun h ↦ hr1 (haO_iff.mp h).2
    constructor
    · rw [hum1_card, htuc, Nat.add_zero, hS1_card]
      simp only [haS1, ↓reduceIte, Nat.add_zero]; exact ih_card
    · rw [hinv_split, htuc, hinv_tu, zero_mul, Nat.add_zero, Nat.add_zero, ih_inv, hO_card,
        hS1_card]; simp only [haO, haS1, ↓reduceIte, Nat.add_zero]

private lemma neg_one_pow_adaptedFinsetInv_compl {n : ℕ} (v : Finset (Fin (2 * n))) :
    (-1 : ℂ) ^ adaptedFinsetInv v (Finset.univ \ v) =
      (-1 : ℂ) ^ ((adaptedOddOnly v).card +
        ((adaptedEvenOnly v).card + (adaptedOddOnly v).card) *
          ((adaptedEvenOnly v).card + (adaptedOddOnly v).card - 1) / 2) := by
  rw [← Nat.choose_two_right]
  let S₁ := adaptedEvenOnly v ∪ adaptedOddOnly v
  have hEO : Disjoint (adaptedEvenOnly v) (adaptedOddOnly v) :=
    Finset.disjoint_left.mpr fun a hE hO ↦
      ((mem_adaptedOddOnly v a).mp hO).1 ((mem_adaptedEvenOnly v a).mp hE).1
  have hS₁ : S₁.card = (adaptedEvenOnly v).card + (adaptedOddOnly v).card :=
    Finset.card_union_of_disjoint hEO
  rw [← hS₁]
  have hind : ∀ m : ℕ, m ≤ n →
      (-1 : ℂ) ^ (v.filter fun r ↦ r.val < 2 * m).card =
        (-1 : ℂ) ^ (S₁.filter fun a ↦ a.val < m).card ∧
      (-1 : ℂ) ^ adaptedFinsetInv (v.filter fun r ↦ r.val < 2 * m)
          ((Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * m) \
            (v.filter fun r ↦ r.val < 2 * m)) =
        (-1 : ℂ) ^ (((adaptedOddOnly v).filter fun a ↦ a.val < m).card +
          (S₁.filter fun a ↦ a.val < m).card.choose 2) := by
    intro m hm
    induction m with
    | zero => simp [adaptedFinsetInv_def]
    | succ m ih =>
      obtain ⟨ih_card, ih_inv⟩ := ih (by omega)
      exact neg_one_pow_adaptedFinsetInv_step v m hm ih_card ih_inv
  have huf : (v.filter fun r : Fin (2 * n) ↦ r.val < 2 * n) = v :=
    Finset.filter_true_of_mem fun r _ ↦ r.isLt
  have hcf : (Finset.univ.filter fun r : Fin (2 * n) ↦ r.val < 2 * n) = Finset.univ :=
    Finset.filter_true_of_mem fun r _ ↦ r.isLt
  have hoddf : (adaptedOddOnly v).filter (fun a : Fin n ↦ a.val < n) = adaptedOddOnly v :=
    Finset.filter_true_of_mem fun a _ ↦ a.isLt
  have hS1f : S₁.filter (fun a : Fin n ↦ a.val < n) = S₁ :=
    Finset.filter_true_of_mem fun a _ ↦ a.isLt
  simpa only [huf, hcf, hoddf, hS1f] using (hind n le_rfl).2

private lemma inner_kahlerConj_left (k : ℕ)
    (α β : ExteriorComplexSpace V k) :
    ⟪kahlerConj V k α, β⟫_ℂ = ⟪kahlerConj V k β, α⟫_ℂ := by
  obtain ⟨x, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective α
  obtain ⟨y, rfl⟩ := WithLp.complexificationEquivTensorLeft.surjective β
  rw [kahlerConj_apply, kahlerConj_apply]
  simp only [LinearEquiv.symm_apply_apply, inner_complexificationEquivTensorLeft]
  induction x using TensorProduct.inductionOn with
  | tmul c u =>
    induction y using TensorProduct.inductionOn with
    | tmul d w =>
      simp only [TauCeti.tmulConj_tmul, LinearMap.BilinForm.sesqComplexification_tmul_tmul,
        starRingEnd_self_apply, innerₗ_apply_apply, real_inner_comm u w]
      ring
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply] at h₁ h₂ ⊢; rw [h₁, h₂]

private lemma eq_of_kahlerWedgePairing_adaptedExteriorVec_eq (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) {k l : ℕ}
    (hkl : k + l = 2 * K.complexDim) {x y : ExteriorComplexSpace V l}
    (h : ∀ w : Finset (Fin (2 * K.complexDim)), ∀ hw : w.card = k,
      kahlerWedgePairing K hkl (adaptedExteriorVec K b w hw) x =
        kahlerWedgePairing K hkl (adaptedExteriorVec K b w hw) y) : x = y := by
  have hall : ∀ z : ExteriorComplexSpace V k, kahlerWedgePairing K hkl z (x - y) = 0 := by
    intro z
    rw [expansion_adaptedExteriorVec K b z, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, h w.1 _, sub_self, mul_zero]
  let u := (kahlerHodgeStar K hkl).symm (x - y)
  let z := kahlerConj V k u
  have hbar : kahlerBarHodgeStar K hkl z = x - y := by
    rw [kahlerBarHodgeStar_apply, show z = kahlerConj V k u from rfl, kahlerConj_kahlerConj]
    exact (kahlerHodgeStar K hkl).apply_symm_apply (x - y)
  have hz0 : ⟪z, z⟫_ℂ = 0 := by
    rw [← kahlerWedgePairing_kahlerBarHodgeStar K hkl z z, hbar]; exact hall z
  have hz : z = 0 := inner_self_eq_zero (𝕜 := ℂ).mp hz0
  have hxy : x - y = 0 := by rw [← hbar, hz, map_zero]
  exact sub_eq_zero.mp hxy

private lemma inner_adaptedExteriorVec_cast (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V) {a b_deg : ℕ} (hab : a = b_deg)
    (t : Finset (Fin (2 * K.complexDim))) (ht : t.card = a)
    (α : ExteriorComplexSpace V b_deg) :
    ⟪adaptedExteriorVec K b t ht, exteriorComplexCast V hab.symm α⟫_ℂ =
      ⟪adaptedExteriorVec K b t (ht.trans hab), α⟫_ℂ := by
  subst hab; simp

private lemma sum_insert_makeSet_eq_zero (K : KahlerVectorSpace V)
    (b : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ V)
    (hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩))
    {k m₀ : ℕ} (O_w E_w : Finset (Fin K.complexDim))
    (hk_card : 2 * (m₀ + 1) + O_w.card + E_w.card = k)
    {α : ExteriorComplexSpace V k} (hprimα : α ∈ primitiveSubspace K k)
    (cEO : Finset (Fin K.complexDim) → ℂ)
    (hcEO_eq : ∀ M : Finset (Fin K.complexDim),
      M ⊆ Finset.univ \ (O_w ∪ E_w) → M.card = m₀ + 1 →
        ∀ hmk : (makeSet O_w E_w M).card = k,
          ⟪adaptedExteriorVec K b (makeSet O_w E_w M) hmk, α⟫_ℂ = cEO M) :
    ∀ M' ∈ (Finset.univ \ (O_w ∪ E_w)).powersetCard ((m₀ + 1) - 1),
      ∑ x ∈ (Finset.univ \ (O_w ∪ E_w)) \ M', cEO (insert x M') = 0 := by
  let R : Finset (Fin K.complexDim) := Finset.univ \ (O_w ∪ E_w)
  intro M' hM'
  have hM'' := Finset.mem_powersetCard.mp hM'
  have hM'R : M' ⊆ R := hM''.1
  have hM'c : M'.card = m₀ := by simpa using hM''.2
  have hk2 : 2 ≤ k := by omega
  let s' := makeSet O_w E_w M'
  have hs'_card : s'.card = k - 2 := by
    have hMO : Disjoint M' O_w := Finset.disjoint_left.mpr fun a ha hO ↦
      (Finset.mem_sdiff.mp (hM'R ha)).2 (Finset.mem_union_left _ hO)
    have hME : Disjoint M' E_w := Finset.disjoint_left.mpr fun a ha hE ↦
      (Finset.mem_sdiff.mp (hM'R ha)).2 (Finset.mem_union_right _ hE)
    rw [card_makeSet hMO hME, hM'c]; omega
  have hk_eq : k = (k - 2) + 2 := by omega
  have hprim_lam : lambdaMap K (k - 2) (exteriorComplexCast V hk_eq α) = 0 :=
    (mem_primitiveSubspace_add_two_iff K (k - 2) (exteriorComplexCast V hk_eq α)).mp
      ((exteriorComplexCast_mem_primitiveSubspace_iff K hk_eq α).mpr hprimα)
  have h0 : ⟪lefschetzMap K (k - 2) (adaptedExteriorVec K b s' hs'_card),
      exteriorComplexCast V hk_eq α⟫_ℂ = 0 := by
    rw [inner_lefschetzMap_eq, hprim_lam, inner_zero_right]
  rw [lefschetzMap_adaptedExteriorVec K b hb, inner_smul_left] at h0
  have hI0 : star (-Complex.I) ≠ 0 := by simp
  have hsum0 : ∑ a : adaptedNoneSet s',
      ⟪adaptedExteriorVec K b (insert ⟨2 * a.1.val, by omega⟩
        (insert ⟨2 * a.1.val + 1, by omega⟩ s')) (by
          have hna := (mem_adaptedNoneSet s' a.1).mp a.2
          have hne : (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim)) ≠
              ⟨2 * a.1.val + 1, by omega⟩ := by simp [Fin.ext_iff]
          rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hne, hna.1]),
            Finset.card_insert_of_notMem hna.2, hs'_card]),
        exteriorComplexCast V hk_eq α⟫_ℂ = 0 := by
    have h1 := (mul_eq_zero.mp h0).resolve_left hI0
    rwa [← sum_inner]
  have hnone : adaptedNoneSet s' = R \ M' := by
    ext a; simp only [mem_adaptedNoneSet, s', mem_makeSet_even, mem_makeSet_odd,
      Finset.mem_sdiff, Finset.mem_univ, true_and, R, Finset.mem_union]
    tauto
  have hterm_eq : ∀ a : adaptedNoneSet s',
      ⟪adaptedExteriorVec K b (insert ⟨2 * a.1.val, by omega⟩
        (insert ⟨2 * a.1.val + 1, by omega⟩ s')) (by
          have hna := (mem_adaptedNoneSet s' a.1).mp a.2
          have hne : (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim)) ≠
              ⟨2 * a.1.val + 1, by omega⟩ := by simp [Fin.ext_iff]
          rw [Finset.card_insert_of_notMem (by simp [Finset.mem_insert, hne, hna.1]),
            Finset.card_insert_of_notMem hna.2, hs'_card]),
        exteriorComplexCast V hk_eq α⟫_ℂ = cEO (insert a.1 M') := by
    intro a
    have ha_in : a.1 ∈ R \ M' := hnone ▸ a.2
    have haR : a.1 ∈ R := (Finset.mem_sdiff.mp ha_in).1
    have haM' : a.1 ∉ M' := (Finset.mem_sdiff.mp ha_in).2
    have hsub : insert a.1 M' ⊆ R := Finset.insert_subset_iff.mpr ⟨haR, hM'R⟩
    have hcard_ins : (insert a.1 M').card = m₀ + 1 := by
      rw [Finset.card_insert_of_notMem haM', hM'c]
    have hMO : Disjoint (insert a.1 M') O_w := Finset.disjoint_left.mpr fun c hc hO ↦
      (Finset.mem_sdiff.mp (hsub hc)).2 (Finset.mem_union_left _ hO)
    have hME : Disjoint (insert a.1 M') E_w := Finset.disjoint_left.mpr fun c hc hE ↦
      (Finset.mem_sdiff.mp (hsub hc)).2 (Finset.mem_union_right _ hE)
    have hmk : (makeSet O_w E_w (insert a.1 M')).card = k := by
      rw [card_makeSet hMO hME, hcard_ins]; exact hk_card
    have hset : insert (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim))
        (insert ⟨2 * a.1.val + 1, by omega⟩ s') = makeSet O_w E_w (insert a.1 M') := by
      ext r; simp only [s', makeSet, Finset.mem_insert, Finset.mem_union,
        pairedFinset_def, Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | ((⟨c, hc, hce⟩ | hE) | hO))
        · exact Or.inl (Or.inl ⟨a.1, Or.inl rfl, Or.inl rfl⟩)
        · exact Or.inl (Or.inl ⟨a.1, Or.inl rfl, Or.inr rfl⟩)
        · exact Or.inl (Or.inl ⟨c, Or.inr hc, hce⟩)
        · exact Or.inl (Or.inr hE)
        · exact Or.inr hO
      · rintro ((⟨c, rfl | hc, hce⟩ | hE) | hO)
        · rcases hce with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨c, hc, hce⟩)))
        · exact Or.inr (Or.inr (Or.inl (Or.inr hE)))
        · exact Or.inr (Or.inr (Or.inr hO))
    rw [inner_adaptedExteriorVec_cast K b hk_eq.symm]
    have hc_eq : ∀ (h1 : (insert ⟨2 * a.1.val, by omega⟩
        (insert ⟨2 * a.1.val + 1, by omega⟩ s')).card = k),
        ⟪adaptedExteriorVec K b (insert ⟨2 * a.1.val, by omega⟩
          (insert ⟨2 * a.1.val + 1, by omega⟩ s')) h1, α⟫_ℂ =
        ⟪adaptedExteriorVec K b (makeSet O_w E_w (insert a.1 M')) hmk, α⟫_ℂ := fun h1 ↦
      congrArg (⟪·, α⟫_ℂ) (adaptedExteriorVec_congr K b h1 hmk hset)
    rw [hc_eq, hcEO_eq (insert a.1 M') hsub hcard_ins hmk]
  have hsum1 : ∑ a : adaptedNoneSet s', cEO (insert a.1 M') = 0 := by
    simpa only [hterm_eq] using hsum0
  rw [Finset.sum_coe_sort (adaptedNoneSet s') fun a ↦ cEO (insert a M'), hnone] at hsum1
  exact hsum1

/-- **Weil's Hodge star identity on primitive `(p, q)`-forms**:
if `α ∈ primitiveBidegreeSubspace K k p q` with `p + q = k ≤ dim_ℂ V` and `k + l = 2 * dim_ℂ V`,
then `⋆_K α = ((-1)^{k(k-1)/2} i^{p - q} / (n - k)!) • L^{n - k} α`. -/
theorem weil_hodgeStar_primitive (K : KahlerVectorSpace V) {k l p q : ℕ}
    (hk : k ≤ K.complexDim) (hpq : p + q = k) (hkl : k + l = 2 * K.complexDim)
    {α : ExteriorComplexSpace V k} (hα : α ∈ primitiveBidegreeSubspace K k p q) :
    kahlerHodgeStar K hkl α =
      (((-1 : ℂ) ^ (k * (k - 1) / 2) * Complex.I ^ ((p : ℤ) - (q : ℤ))) /
          ((K.complexDim - k).factorial : ℂ)) •
        exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = l)
          (lefschetzPow K k (K.complexDim - k) α) := by
  rw [mem_primitiveBidegreeSubspace_iff] at hα
  rcases hα with ⟨hprimα, hbidα⟩
  obtain ⟨b, hb⟩ := K.J.exists_adapted_orthonormalBasis K.norm_J K.complexDim K.finrank_eq
  refine eq_of_kahlerWedgePairing_adaptedExteriorVec_eq K b hkl fun w hw ↦ ?_
  let n := K.complexDim
  let m_w := (adaptedBothSet w).card
  let E_w := adaptedEvenOnly w
  let O_w := adaptedOddOnly w
  let D_w := adaptedNoneSet w
  obtain ⟨hpart, hcard⟩ := adapted_sets_partition w
  have hd_eq : D_w.card = (n - k) + m_w := by
    change (adaptedNoneSet w).card = (K.complexDim - k) + (adaptedBothSet w).card
    omega
  let s_img := w.image adaptedSwapParity
  have hs_img_card : s_img.card = k := by rw [card_image_adaptedSwapParity, hw]
  have hs_eq : s_img = makeSet O_w E_w (adaptedBothSet w) := by
    ext r
    rcases Nat.even_or_odd r.val with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hrlt := r.isLt; let a' : Fin n := ⟨a, by omega⟩
      have hreq : r = ⟨2 * a'.val, by omega⟩ := Fin.ext (by dsimp [a']; omega)
      rw [hreq, mem_makeSet_even]
      simp only [s_img, Finset.mem_image, O_w, mem_adaptedBothSet, mem_adaptedOddOnly]
      constructor
      · rintro ⟨r₀, hr₀, hr₀eq⟩
        have hr₀_eq : r₀ = ⟨2 * a'.val + 1, by omega⟩ := by
          calc r₀ = adaptedSwapParity (adaptedSwapParity r₀) :=
                (adaptedSwapParity_swapParity r₀).symm
            _ = adaptedSwapParity ⟨2 * a'.val, by omega⟩ := by rw [hr₀eq]
            _ = ⟨2 * a'.val + 1, by omega⟩ := adaptedSwapParity_even a'
        rw [hr₀_eq] at hr₀
        by_cases h0 : (⟨2 * a'.val, by omega⟩ : Fin (2 * n)) ∈ w
        · exact Or.inl ⟨h0, hr₀⟩
        · exact Or.inr ⟨h0, hr₀⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨⟨2 * a'.val + 1, by omega⟩, h1,
          adaptedSwapParity_odd a'⟩
    · have hrlt := r.isLt; let a' : Fin n := ⟨a, by omega⟩
      have hreq : r = ⟨2 * a'.val + 1, by omega⟩ := Fin.ext (by dsimp [a']; omega)
      rw [hreq, mem_makeSet_odd]
      simp only [s_img, Finset.mem_image, E_w, mem_adaptedBothSet, mem_adaptedEvenOnly]
      constructor
      · rintro ⟨r₀, hr₀, hr₀eq⟩
        have hr₀_eq : r₀ = ⟨2 * a'.val, by omega⟩ := by
          calc r₀ = adaptedSwapParity (adaptedSwapParity r₀) :=
                (adaptedSwapParity_swapParity r₀).symm
            _ = adaptedSwapParity ⟨2 * a'.val + 1, by omega⟩ := by rw [hr₀eq]
            _ = ⟨2 * a'.val, by omega⟩ := adaptedSwapParity_odd a'
        rw [hr₀_eq] at hr₀
        by_cases h1 : (⟨2 * a'.val + 1, by omega⟩ : Fin (2 * n)) ∈ w
        · exact Or.inl ⟨hr₀, h1⟩
        · exact Or.inr ⟨hr₀, h1⟩
      · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> exact ⟨⟨2 * a'.val, by omega⟩, h0,
          adaptedSwapParity_even a'⟩
  have hs_img_even : (s_img.filter fun r ↦ Even r.val).card = m_w + O_w.card := by
    rw [hs_eq]
    exact card_filter_even_makeSet (Finset.disjoint_left.mpr fun a hB hO ↦
      ((mem_adaptedOddOnly w a).mp hO).1 ((mem_adaptedBothSet w a).mp hB).1)
  have hs_img_odd : (s_img.filter fun r ↦ ¬ Even r.val).card = m_w + E_w.card := by
    have hsum := s_img.card_filter_add_card_filter_not (fun r ↦ Even r.val)
    have hk_part : k = 2 * m_w + O_w.card + E_w.card := by rw [← hw, hcard]; ring
    rw [hs_img_card, hs_img_even] at hsum; omega
  have hLHS : kahlerWedgePairing K hkl (adaptedExteriorVec K b w hw) (kahlerHodgeStar K hkl α) =
      (-1 : ℂ) ^ m_w * ⟪adaptedExteriorVec K b s_img hs_img_card, α⟫_ℂ := by
    have hbar : kahlerHodgeStar K hkl α = kahlerBarHodgeStar K hkl (kahlerConj V k α) := by
      rw [kahlerBarHodgeStar_apply, kahlerConj_kahlerConj]
    rw [hbar, kahlerWedgePairing_kahlerBarHodgeStar, inner_kahlerConj_left,
      kahlerConj_adaptedExteriorVec K b w hw, inner_smul_left, map_pow, map_neg, map_one]
  let coeff := ((-1 : ℂ) ^ (k * (k - 1) / 2) * Complex.I ^ ((p : ℤ) - (q : ℤ))) /
    ((n - k).factorial : ℂ)
  let R : Finset (Fin n) := Finset.univ \ (O_w ∪ E_w)
  let cEO : Finset (Fin n) → ℂ := fun M ↦
    if hM : (makeSet O_w E_w M).card = k then
      ⟪adaptedExteriorVec K b (makeSet O_w E_w M) hM, α⟫_ℂ
    else 0
  have hcEO_card : ∀ M : Finset (Fin n), M ⊆ R → M.card = m_w →
      (makeSet O_w E_w M).card = k := fun M hMR hMc ↦ by
    have hMO : Disjoint M O_w := Finset.disjoint_left.mpr fun a ha hO ↦
      (Finset.mem_sdiff.mp (hMR ha)).2 (Finset.mem_union_left _ hO)
    have hME : Disjoint M E_w := Finset.disjoint_left.mpr fun a ha hE ↦
      (Finset.mem_sdiff.mp (hMR ha)).2 (Finset.mem_union_right _ hE)
    rw [card_makeSet hMO hME, hMc, ← hw, hcard]; ring
  let invSign : ℂ :=
    (-1 : ℂ) ^ (O_w.card + (E_w.card + O_w.card) * (E_w.card + O_w.card - 1) / 2)
  have hRHS_rew : kahlerWedgePairing K hkl (adaptedExteriorVec K b w hw)
        (coeff • exteriorComplexCast V (by omega : k + 2 * (n - k) = l)
          (lefschetzPow K k (n - k) α)) =
      coeff * ((n - k).factorial : ℂ) * (-Complex.I) ^ (n - k) * Complex.I ^ n * invSign *
        ∑ M ∈ D_w.powersetCard m_w, cEO M := by
    rw [map_smul, kahlerWedgePairing_exteriorComplexCast_right K
        (by omega : k + 2 * (n - k) = l) (by omega : k + (k + 2 * (n - k)) = 2 * n) hkl,
      ← kahlerWedgePairing_lefschetzPow_left K (by omega : (k + 2 * (n - k)) + k = 2 * n)
        (by omega : k + (k + 2 * (n - k)) = 2 * n),
      lefschetzPow_adaptedExteriorVec K b hb (n - k) w hw, map_smul, LinearMap.smul_apply,
      map_sum, LinearMap.sum_apply]
    have hterm : ∀ T : D_w.powersetCard (n - k),
        (kahlerWedgePairing K (by omega : (k + 2 * (n - k)) + k = 2 * n))
          (adaptedExteriorVec K b (w ∪ pairedFinset T.1) (by
            have hT := Finset.mem_powersetCard.mp T.2
            rw [Finset.card_union_of_disjoint (disjoint_pairedFinset_of_subset_adaptedNoneSet hT.1),
              hw, card_pairedFinset, hT.2])) α =
          invSign * Complex.I ^ n * cEO (D_w \ T.1) := fun T ↦ by
      have hT := Finset.mem_powersetCard.mp T.2
      let v := w ∪ pairedFinset T.1
      have hv_card : v.card = k + 2 * (n - k) := by
        rw [Finset.card_union_of_disjoint (disjoint_pairedFinset_of_subset_adaptedNoneSet hT.1),
          hw, card_pairedFinset, hT.2]
      let comp := Finset.univ \ v
      have hcomp_eq : comp = makeSet O_w E_w (D_w \ T.1) :=
        compl_union_pairedFinset_eq w T.1 hT.1
      have hcomp_card : comp.card = k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hv_card]; omega
      have hEv : adaptedEvenOnly v = E_w := by
        ext a; rw [mem_adaptedEvenOnly]; dsimp only [v, E_w]
        simp only [Finset.mem_union, mem_pairedFinset_even, mem_pairedFinset_odd,
          mem_adaptedEvenOnly]
        constructor
        · rintro ⟨h0 | hT0, hn1⟩
          · exact ⟨h0, fun h1 ↦ hn1 (Or.inl h1)⟩
          · exact False.elim (hn1 (Or.inr hT0))
        · rintro ⟨h0, hn1⟩
          refine ⟨Or.inl h0, fun h ↦
            h.elim hn1 (fun haT ↦ ((mem_adaptedNoneSet w a).mp (hT.1 haT)).1 h0)⟩
      have hOv : adaptedOddOnly v = O_w := by
        ext a; rw [mem_adaptedOddOnly]; dsimp only [v, O_w]
        simp only [Finset.mem_union, mem_pairedFinset_even, mem_pairedFinset_odd,
          mem_adaptedOddOnly]
        constructor
        · rintro ⟨hn0, h1 | hT1⟩
          · exact ⟨fun h0 ↦ hn0 (Or.inl h0), h1⟩
          · exact False.elim (hn0 (Or.inr hT1))
        · rintro ⟨hn0, h1⟩
          refine ⟨fun h ↦
            h.elim hn0 (fun haT ↦ ((mem_adaptedNoneSet w a).mp (hT.1 haT)).2 h1), Or.inl h1⟩
      have hinv : (-1 : ℂ) ^ adaptedFinsetInv v comp = invSign := by
        simpa only [comp, invSign, hEv, hOv] using neg_one_pow_adaptedFinsetInv_compl v
      conv_lhs =>
        arg 2
        rw [expansion_adaptedExteriorVec K b α]
      rw [map_sum]
      let comp' : (Finset.univ : Finset (Fin (2 * n))).powersetCard k :=
        ⟨comp, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcomp_card⟩⟩
      rw [Finset.sum_eq_single comp']
      · rw [map_smul, smul_eq_mul, kahlerWedgePairing_adaptedExteriorVec K b hb,
          ite_eq_left_iff.mpr (fun hd ↦ False.elim (hd disjoint_sdiff_self_right)), hinv]
        have hce : cEO (D_w \ T.1) = ⟪adaptedExteriorVec K b comp hcomp_card, α⟫_ℂ := by
          dsimp only [cEO]
          have hc' : (makeSet O_w E_w (D_w \ T.1)).card = k := by rw [← hcomp_eq]; exact hcomp_card
          simp only [hc', ↓reduceDIte]
          exact congrArg (⟪·, α⟫_ℂ) (adaptedExteriorVec_congr K b hc' hcomp_card hcomp_eq.symm)
        rw [hce]; ring
      · intro s _ hsne
        rw [map_smul, smul_eq_mul]
        have hnotd : ¬ Disjoint v s.1 := by
          intro hd
          apply hsne; apply Subtype.ext
          have hs_sub : s.1 ⊆ comp := Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, hd.symm⟩
          exact Finset.eq_of_subset_of_card_le hs_sub
            (by rw [hcomp_card, (Finset.mem_powersetCard.mp s.2).2])
        rw [kahlerWedgePairing_adaptedExteriorVec K b hb,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hnotd h)), mul_zero]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_coe_sort (D_w.powersetCard (n - k)) fun T ↦ cEO (D_w \ T)]
    have hbij : ∑ T ∈ D_w.powersetCard (n - k), cEO (D_w \ T) =
        ∑ M ∈ D_w.powersetCard m_w, cEO M := by
      refine Finset.sum_bij (fun T _ ↦ D_w \ T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro T hT
        have hT' := Finset.mem_powersetCard.mp hT
        exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
          by rw [Finset.card_sdiff_of_subset hT'.1, hd_eq]; omega⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hT₁).1
        have h2 := Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp hT₂).1
        rw [← h1, ← h2, heq]
      · intro M hM
        have hM' := Finset.mem_powersetCard.mp hM
        refine ⟨D_w \ M, Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
          by rw [Finset.card_sdiff_of_subset hM'.1, hd_eq]; omega⟩,
          Finset.sdiff_sdiff_eq_self hM'.1⟩
    rw [hbij]; ring
  rw [hLHS, hRHS_rew]
  have hcEO_zero_of_ne : ∀ M : Finset (Fin n), M ⊆ R → M.card = m_w →
      (m_w + O_w.card ≠ p ∨ m_w + E_w.card ≠ q) → cEO M = 0 := fun M hMR hMc hne ↦ by
    dsimp only [cEO]
    have hMk := hcEO_card M hMR hMc
    simp only [hMk, ↓reduceDIte]
    have hMO : Disjoint M O_w := Finset.disjoint_left.mpr fun a ha hO ↦
      (Finset.mem_sdiff.mp (hMR ha)).2 (Finset.mem_union_left _ hO)
    have hME : Disjoint M E_w := Finset.disjoint_left.mpr fun a ha hE ↦
      (Finset.mem_sdiff.mp (hMR ha)).2 (Finset.mem_union_right _ hE)
    have hne' : ((makeSet O_w E_w M).filter (fun r ↦ Even r.val)).card ≠ p ∨
        ((makeSet O_w E_w M).filter (fun r ↦ ¬ Even r.val)).card ≠ q := by
      rw [card_filter_even_makeSet hMO, card_filter_odd_makeSet hME, hMc]; exact hne
    refine (bidegreeSubspace_orthogonal K k ?_).inner_eq
      (adaptedExteriorVec_mem_bidegreeSubspace K b hb (makeSet O_w E_w M) hMk) hbidα
    intro heq
    exact hne'.elim (fun h ↦ h (congrArg Prod.fst heq)) (fun h ↦ h (congrArg Prod.snd heq))
  have hDwR : D_w ⊆ R := fun a ha ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
    intro hOE
    have haD := (mem_adaptedNoneSet w a).mp ha
    rcases Finset.mem_union.mp hOE with hO | hE
    · exact haD.2 ((mem_adaptedOddOnly w a).mp hO).2
    · exact haD.1 ((mem_adaptedEvenOnly w a).mp hE).1⟩
  by_cases hpq_match : m_w + O_w.card = p ∧ m_w + E_w.card = q
  · have hsum_eval : ∑ M ∈ D_w.powersetCard m_w, cEO M =
        (-1 : ℂ) ^ m_w * ⟪adaptedExteriorVec K b s_img hs_img_card, α⟫_ℂ := by
      have hsimg_eq : makeSet O_w E_w (adaptedBothSet w) = s_img := hs_eq.symm
      have hRDw : R \ D_w = adaptedBothSet w := by
        ext a; simp only [R, D_w, O_w, E_w, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, mem_adaptedOddOnly, mem_adaptedEvenOnly, mem_adaptedNoneSet,
          mem_adaptedBothSet]
        tauto
      have hRcard : D_w.card + m_w = R.card := by
        have hUR := Finset.card_sdiff_of_subset hDwR
        have hle := Finset.card_le_card hDwR
        rw [hRDw] at hUR
        change m_w = R.card - D_w.card at hUR
        omega
      have hcEO_both : cEO (R \ D_w) = ⟪adaptedExteriorVec K b s_img hs_img_card, α⟫_ℂ := by
        rw [hRDw]; dsimp only [cEO]
        have hmk : (makeSet O_w E_w (adaptedBothSet w)).card = k := by
          rw [hsimg_eq]; exact hs_img_card
        simp only [hmk, ↓reduceDIte]
        exact congrArg (⟪·, α⟫_ℂ) (adaptedExteriorVec_congr K b hmk hs_img_card hsimg_eq)
      cases hm0 : m_w with
      | zero =>
        have hDw_eq : D_w = R := Finset.eq_of_subset_of_card_le hDwR (by omega)
        have hR_eq : R \ D_w = ∅ := by rw [hDw_eq, Finset.sdiff_self]
        rw [Finset.powersetCard_zero, Finset.sum_singleton, ← hR_eq, hcEO_both, pow_zero, one_mul]
      | succ m₀ =>
        have hcEO_eq : ∀ M : Finset (Fin n), M ⊆ R → M.card = m₀ + 1 →
            ∀ hmk : (makeSet O_w E_w M).card = k,
              ⟪adaptedExteriorVec K b (makeSet O_w E_w M) hmk, α⟫_ℂ = cEO M := by
          intro M _ _ hmk; dsimp only [cEO]; simp only [hmk, ↓reduceDIte]
        have hprim_cEO := sum_insert_makeSet_eq_zero K b hb O_w E_w
          (by rw [← hm0, ← hw, hcard]; ring)
          hprimα cEO hcEO_eq
        have hcomb := sum_powersetCard_compl_eq_of_sum_insert_eq_zero R (m₀ + 1) cEO
          hprim_cEO D_w hDwR (by rw [← hm0]; exact hRcard)
        rwa [hcEO_both] at hcomb
    rw [hsum_eval]
    have hfac : ((n - k).factorial : ℂ) ≠ 0 := by positivity
    have hmul1 : coeff * ((n - k).factorial : ℂ) =
        (-1 : ℂ) ^ (k * (k - 1) / 2) * Complex.I ^ ((p : ℤ) - (q : ℤ)) := by
      dsimp only [coeff]; field_simp
    have hnegI : (-Complex.I) ^ (n - k) = (-1 : ℂ) ^ (n - k) * Complex.I ^ (n - k) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hIpow : Complex.I ^ ((p : ℤ) - (q : ℤ)) * Complex.I ^ (n - k) * Complex.I ^ n =
        (-1 : ℂ) ^ (n - m_w - E_w.card) := by
      rw [← zpow_natCast Complex.I (n - k), ← zpow_natCast Complex.I n,
        ← zpow_add₀ Complex.I_ne_zero, ← zpow_add₀ Complex.I_ne_zero]
      have hkn : k ≤ n := hk
      have hmn_le : m_w + E_w.card ≤ n := by omega
      have hm_le : m_w ≤ n := by omega
      have hE_le : E_w.card ≤ n - m_w := by omega
      have hp_eq : p = m_w + O_w.card := hpq_match.1.symm
      have hq_eq : q = m_w + E_w.card := hpq_match.2.symm
      have hkpq : k = p + q := hpq.symm
      have hexp : ((p : ℤ) - (q : ℤ)) + ((n - k : ℕ) : ℤ) + (n : ℤ) =
          2 * ((n - m_w - E_w.card : ℕ) : ℤ) := by
        zify [hkn, hm_le, hmn_le, hE_le] at hkpq hp_eq hq_eq ⊢; linarith
      rw [hexp, zpow_mul, zpow_natCast,
        show (Complex.I ^ (2 : ℤ)) = (-1 : ℂ) by norm_num [Complex.I_sq]]
    have hsign : (-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ (n - k) *
        (-1 : ℂ) ^ (n - m_w - E_w.card) * invSign = 1 := by
      let s₁ := E_w.card + O_w.card
      have hk_eq : k = s₁ + 2 * m_w := by dsimp [s₁]; omega
      have hch : (-1 : ℂ) ^ (k * (k - 1) / 2) = (-1 : ℂ) ^ (s₁ * (s₁ - 1) / 2 + m_w) := by
        rw [hk_eq]; exact neg_one_pow_choose_two_add_two_mul s₁ m_w
      rw [hch, neg_one_pow_sub_eq_add n k hk,
        show n - m_w - E_w.card = n - (m_w + E_w.card) by omega,
        neg_one_pow_sub_eq_add n (m_w + E_w.card) (by omega)]
      dsimp only [invSign]
      have hsum_nat : s₁ * (s₁ - 1) / 2 + m_w + (n + k) + (n + (m_w + E_w.card)) +
          (O_w.card + s₁ * (s₁ - 1) / 2) =
          0 + 2 * (s₁ * (s₁ - 1) / 2 + n + 2 * m_w + E_w.card + O_w.card) := by
        have hk' : k = E_w.card + O_w.card + 2 * m_w := hk_eq
        dsimp [s₁] at hk' ⊢; linarith
      rw [← pow_add, ← pow_add, ← pow_add, hsum_nat, neg_one_pow_add_two_mul, pow_zero]
    symm; calc
      coeff * ((n - k).factorial : ℂ) * (-Complex.I) ^ (n - k) * Complex.I ^ n * invSign *
          ((-1 : ℂ) ^ m_w * ⟪adaptedExteriorVec K b s_img hs_img_card, α⟫_ℂ)
        = ((-1 : ℂ) ^ (k * (k - 1) / 2) * (-1 : ℂ) ^ (n - k) *
            (Complex.I ^ ((p : ℤ) - (q : ℤ)) * Complex.I ^ (n - k) * Complex.I ^ n) *
            invSign) * ((-1 : ℂ) ^ m_w * ⟪adaptedExteriorVec K b s_img hs_img_card, α⟫_ℂ) := by
          rw [hmul1, hnegI]; ring
      _ = (-1 : ℂ) ^ m_w * ⟪adaptedExteriorVec K b s_img hs_img_card, α⟫_ℂ := by
          rw [hIpow, hsign, one_mul]
  · have hLHS0 : ⟪adaptedExteriorVec K b s_img hs_img_card, α⟫_ℂ = 0 := by
      refine (bidegreeSubspace_orthogonal K k ?_).inner_eq
        (adaptedExteriorVec_mem_bidegreeSubspace K b hb s_img hs_img_card) hbidα
      intro heq; apply hpq_match
      exact ⟨hs_img_even.symm.trans (congrArg Prod.fst heq),
        hs_img_odd.symm.trans (congrArg Prod.snd heq)⟩
    have hRHS0 : ∑ M ∈ D_w.powersetCard m_w, cEO M = 0 := Finset.sum_eq_zero fun M hM ↦ by
      have hM' := Finset.mem_powersetCard.mp hM
      exact hcEO_zero_of_ne M (hM'.1.trans hDwR) hM'.2 (not_and_or.mp hpq_match)
    rw [hLHS0, mul_zero, hRHS0, mul_zero]

/-- Operator form of Weil's identity on `primitiveSubspace K k`:
`⋆_K α = ((-1)^{k(k-1)/2} / (n - k)!) • L^{n - k} (C_K α)`. -/
theorem weil_hodgeStar_primitive_eq_weilOperator (K : KahlerVectorSpace V) {k l : ℕ}
    (hk : k ≤ K.complexDim) (hkl : k + l = 2 * K.complexDim)
    {α : ExteriorComplexSpace V k} (hα : α ∈ primitiveSubspace K k) :
    kahlerHodgeStar K hkl α =
      ((-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ)) •
        exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = l)
          (lefschetzPow K k (K.complexDim - k) (weilOperator K k α)) := by
  conv_lhs => rw [← bidegree_decomp_sum K k α]
  conv_rhs => rw [← bidegree_decomp_sum K k α]
  simp only [map_sum]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hp : p.val + (k - p.val) = k := by have := p.isLt; omega
  have hbp : bidegreeProjection K k p.val (k - p.val) α ∈
      bidegreeSubspace K k p.val (k - p.val) := by
    rw [bidegreeProjection_def]; exact Submodule.starProjection_apply_mem _ _
  have hmem : bidegreeProjection K k p.val (k - p.val) α ∈
      primitiveBidegreeSubspace K k p.val (k - p.val) :=
    (mem_primitiveBidegreeSubspace_iff K k p.val (k - p.val) _).mpr
      ⟨bidegreeProjection_mem_primitiveSubspace K hα, hbp⟩
  rw [weil_hodgeStar_primitive K hk hp hkl hmem,
    weilOperator_apply_of_mem K hp hbp, map_smul, map_smul, smul_smul]
  congr 1; ring

/-- Conjugate-linear Hodge star `⋆̄_K α = ⋆_K ᾱ` on `primitiveSubspace K k`:
`⋆̄_K α = ((-1)^{k(k-1)/2} / (n - k)!) • L^{n - k} (C_K ᾱ)`. -/
theorem weil_barHodgeStar_primitive (K : KahlerVectorSpace V) {k l : ℕ}
    (hk : k ≤ K.complexDim) (hkl : k + l = 2 * K.complexDim)
    {α : ExteriorComplexSpace V k} (hα : α ∈ primitiveSubspace K k) :
    kahlerBarHodgeStar K hkl α =
      ((-1 : ℂ) ^ (k * (k - 1) / 2) / ((K.complexDim - k).factorial : ℂ)) •
        exteriorComplexCast V (by omega : k + 2 * (K.complexDim - k) = l)
          (lefschetzPow K k (K.complexDim - k) (weilOperator K k (kahlerConj V k α))) := by
  rw [kahlerBarHodgeStar_apply]
  exact weil_hodgeStar_primitive_eq_weilOperator K hk hkl
    ((kahlerConj_mem_primitiveSubspace_iff K α).mpr hα)

end WeilIdentity

/-! ### 3. Non-Degenerate Witness on `stdKahlerVectorSpace 2` -/

section Witness

open scoped RealInnerProductSpace

/-- Non-degenerate witness for `weil_hodgeStar_primitive` on `stdKahlerVectorSpace 2` (`ℝ⁴`):
exhibits explicit unit-norm primitive `(1, 1)`- and `(2, 0)`-forms on which `kahlerHodgeStar`
acts as `-1` and `+1`, respectively. -/
theorem stdKahlerVectorSpace_weil_witness :
    let K := stdKahlerVectorSpace 2
    let h22 : 2 + 2 = 2 * K.complexDim := by rw [stdKahlerVectorSpace_complexDim]
    ∃ (α₁₁ α₂₀ : ExteriorComplexSpace (EuclideanSpace ℝ (Fin 4)) 2),
      α₁₁ ∈ primitiveBidegreeSubspace K 2 1 1 ∧ α₁₁ ≠ 0 ∧ ‖α₁₁‖ = 1 ∧
      kahlerHodgeStar K h22 α₁₁ = -α₁₁ ∧
      α₂₀ ∈ primitiveBidegreeSubspace K 2 2 0 ∧ α₂₀ ≠ 0 ∧ ‖α₂₀‖ = 1 ∧
      kahlerHodgeStar K h22 α₂₀ = α₂₀ := by
  intro K h22
  have hdim : K.complexDim = 2 := stdKahlerVectorSpace_complexDim 2
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  have hb : ∀ a : Fin K.complexDim, b ⟨2 * a.val + 1, by omega⟩ = K.J (b ⟨2 * a.val, by omega⟩) :=
    fun a ↦ by
      have ha' : a.val < 2 := by have := a.isLt; omega
      exact (stdKahlerVectorSpace_J_basisFun_even 2 ⟨a.val, ha'⟩).symm
  let b' : OrthonormalBasis (Fin (2 * K.complexDim)) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    b.reindex (finCongr (by rw [hdim]))
  have hb' : ∀ a : Fin K.complexDim,
      b' ⟨2 * a.val + 1, by omega⟩ = K.J (b' ⟨2 * a.val, by omega⟩) := fun a ↦ by
    simpa [b'] using hb a
  let s₁₁ : Finset (Fin (2 * K.complexDim)) :=
    {⟨0, by rw [hdim]; omega⟩, ⟨3, by rw [hdim]; omega⟩}
  let s₂₀ : Finset (Fin (2 * K.complexDim)) :=
    {⟨0, by rw [hdim]; omega⟩, ⟨2, by rw [hdim]; omega⟩}
  have hs11_card : s₁₁.card = 2 := by simp [s₁₁, Fin.ext_iff]
  have hs20_card : s₂₀.card = 2 := by simp [s₂₀, Fin.ext_iff]
  let α₁₁ := adaptedExteriorVec K b' s₁₁ hs11_card
  let α₂₀ := adaptedExteriorVec K b' s₂₀ hs20_card
  have hnorm : ∀ s : Finset (Fin (2 * K.complexDim)), ∀ hs : s.card = 2,
      ‖adaptedExteriorVec K b' s hs‖ = 1 := fun s hs ↦ by
    have hsq : ‖adaptedExteriorVec K b' s hs‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (adaptedExteriorVec K b' s hs))
      rw [inner_adaptedExteriorVec_eq_ite, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        Complex.one_re] at hre
      exact_mod_cast hre.symm
    nlinarith [norm_nonneg (adaptedExteriorVec K b' s hs)]
  have hprim_of_disj : ∀ s : Finset (Fin (2 * K.complexDim)), ∀ hs : s.card = 2,
      (∀ a : adaptedNoneSet (∅ : Finset (Fin (2 * K.complexDim))),
        insert (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim))
          (insert ⟨2 * a.1.val + 1, by omega⟩ ∅) ≠ s) →
      adaptedExteriorVec K b' s hs ∈ primitiveSubspace K 2 := fun s hs hne ↦ by
    rw [mem_primitiveSubspace_add_two_iff]
    refine eq_of_inner_adaptedExteriorVec_eq K b' fun t ht ↦ ?_
    have ht0 : t = ∅ := Finset.card_eq_zero.mp ht
    subst ht0
    rw [inner_zero_right, ← inner_lefschetzMap_eq, lefschetzMap_adaptedExteriorVec K b' hb',
      inner_smul_left, sum_inner]
    rw [Finset.sum_eq_zero (fun a _ ↦ ?_), mul_zero]
    rw [inner_adaptedExteriorVec_eq_ite, ite_eq_right_iff.mpr (fun h ↦ False.elim (hne a h))]
  have h11_bid : α₁₁ ∈ bidegreeSubspace K 2 1 1 := by
    have hmem := adaptedExteriorVec_mem_bidegreeSubspace K b' hb' s₁₁ hs11_card
    have hev : (s₁₁.filter fun r ↦ Even r.val).card = 1 := by
      simp only [s₁₁, Finset.filter_insert, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte,
        Finset.filter_singleton, show ¬ Even (3 : ℕ) by rintro ⟨m, hm⟩; omega,
        Finset.card_insert_of_notMem, Finset.notMem_empty, not_false_eq_true, Finset.card_empty]
    have hod : (s₁₁.filter fun r ↦ ¬ Even r.val).card = 1 := by
      have := s₁₁.card_filter_add_card_filter_not (fun r ↦ Even r.val)
      rw [hs11_card, hev] at this; omega
    rwa [hev, hod] at hmem
  have h20_bid : α₂₀ ∈ bidegreeSubspace K 2 2 0 := by
    have hmem := adaptedExteriorVec_mem_bidegreeSubspace K b' hb' s₂₀ hs20_card
    have h02 : (⟨0, by rw [hdim]; omega⟩ : Fin (2 * K.complexDim)) ≠
        ⟨2, by rw [hdim]; omega⟩ := by simp [Fin.ext_iff]
    have hev : (s₂₀.filter fun r ↦ Even r.val).card = 2 := by
      simp only [s₂₀, Finset.filter_insert, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte,
        Finset.filter_singleton, show Even (2 : ℕ) from ⟨1, rfl⟩]
      exact Finset.card_pair h02
    have hod : (s₂₀.filter fun r ↦ ¬ Even r.val).card = 0 := by
      have := s₂₀.card_filter_add_card_filter_not (fun r ↦ Even r.val)
      rw [hs20_card, hev] at this; omega
    rwa [hev, hod] at hmem
  have h11_prim : α₁₁ ∈ primitiveSubspace K 2 := hprim_of_disj s₁₁ hs11_card fun a heq ↦ by
    have ha0 : (⟨2 * a.1.val, by omega⟩ : Fin (2 * K.complexDim)) ∈ s₁₁ :=
      heq ▸ Finset.mem_insert_self _ _
    have ha1 : (⟨2 * a.1.val + 1, by omega⟩ : Fin (2 * K.complexDim)) ∈ s₁₁ :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [s₁₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha0 ha1
    dsimp at ha0 ha1; omega
  have h20_prim : α₂₀ ∈ primitiveSubspace K 2 := hprim_of_disj s₂₀ hs20_card fun a heq ↦ by
    have ha1 : (⟨2 * a.1.val + 1, by omega⟩ : Fin (2 * K.complexDim)) ∈ s₂₀ :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [s₂₀, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at ha1
    dsimp at ha1; omega
  have h11_pb : α₁₁ ∈ primitiveBidegreeSubspace K 2 1 1 :=
    (mem_primitiveBidegreeSubspace_iff K 2 1 1 α₁₁).mpr ⟨h11_prim, h11_bid⟩
  have h20_pb : α₂₀ ∈ primitiveBidegreeSubspace K 2 2 0 :=
    (mem_primitiveBidegreeSubspace_iff K 2 2 0 α₂₀).mpr ⟨h20_prim, h20_bid⟩
  have hn11 : α₁₁ ≠ 0 := fun h ↦ by
    have hn : ‖α₁₁‖ = 1 := hnorm s₁₁ hs11_card; simp [h] at hn
  have hn20 : α₂₀ ≠ 0 := fun h ↦ by
    have hn : ‖α₂₀‖ = 1 := hnorm s₂₀ hs20_card; simp [h] at hn
  have hcast0 : ∀ {a : ℕ} (ha : a = 0) (hb : 2 + 2 * a = 2)
      (x : ExteriorComplexSpace (EuclideanSpace ℝ (Fin 4)) 2),
      exteriorComplexCast _ hb (lefschetzPow K 2 a x) = x := by
    intro a ha hb x; subst ha; simp
  have h0 : K.complexDim - 2 = 0 := by omega
  have hw11 : kahlerHodgeStar K h22 α₁₁ = -α₁₁ := by
    rw [weil_hodgeStar_primitive K (by omega) (by omega) h22 h11_pb, hcast0 h0, h0]; norm_num
  have hw20 : kahlerHodgeStar K h22 α₂₀ = α₂₀ := by
    rw [weil_hodgeStar_primitive K (by omega) (by omega) h22 h20_pb, hcast0 h0, h0]
    norm_num [Complex.I_sq]
  exact ⟨α₁₁, α₂₀, h11_pb, hn11, hnorm s₁₁ hs11_card, hw11,
    h20_pb, hn20, hnorm s₂₀ hs20_card, hw20⟩

end Witness

end Geometry.Kahler.LinearHodge
