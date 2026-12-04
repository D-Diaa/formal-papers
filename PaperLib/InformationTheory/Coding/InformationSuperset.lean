module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Information Super-Sets for Linear Codes and Straggler-Resilient Evaluation

This module develops $S$-information super-sets for linear codes, minimum worker complexity,
affine-linear substitution on multivariate polynomials, and straggler-resilient Reed--Muller
evaluation recovery:

1. **Information super-sets and bounds**: `InformationTheory.IsInformationSuperset` requires every
   submultiset $T' \le T$ with $\lvert T \rvert \le \lvert T' \rvert + S$ to support an
   information set $J \subseteq \{x \mid x \in T'\}$ for $C$. We establish the $S = 0$
   characterization (`InformationTheory.isInformationSuperset_zero_iff`), multiset and straggler
   monotonicity (`InformationTheory.IsInformationSuperset.mono`,
   `InformationTheory.IsInformationSuperset.mono_straggler`), coordinate-reindexing invariance, the
   dimension lower bound $\dim_F C + S \le \lvert T \rvert$
   (`InformationTheory.IsInformationSuperset.finrank_add_le_card`), and the $(S + 1)$-replication
   upper bound (`InformationTheory.exists_isInformationSuperset_card_eq`).
2. **Minimum super-set size and Reed--Muller worker count**:
   `InformationTheory.minInformationSupersetSize` and `InformationTheory.reedMullerMinWorkerCount`
   formalize $L(C, S)$ and $L_q(d, m, S)$, with attainment
   (`InformationTheory.exists_isInformationSuperset_card_eq_minInformationSupersetSize`) and
   two-sided bounds $\dim_F C + S \le L(C, S) \le (S + 1)\dim_F C$.
3. **Affine substitution and straggler-resilient Reed--Muller decoding**:
   `InformationTheory.affineSubstMvPolynomial` substitutes
   $X_j \mapsto \tilde{x}_j - \sum_i G_{i,j} T_i$, preserving total degree
   (`InformationTheory.totalDegree_affineSubstMvPolynomial_le`) and landing in
   `reedMullerCode F (d : ℤ) m`
   (`InformationTheory.eval_affineSubstMvPolynomial_mem_reedMullerCode`).
   `InformationTheory.stragglerDecoder` constructs an explicit $F$-linear decoder from any
   surviving worker set of size at least $N - S$, and `InformationTheory.stragglerDecoder_spec`
   proves exact recovery of $f(x)$ at evaluation point $k$.
4. **Concrete $\mathbb{F}_2$ witnesses (`m = 2`, `d = 1`, `S = 1`)**: every $3$-point subset of
   $\mathbb{F}_2^2$ is an information set of $\mathcal{R}_2(1, 2)$, the $4$-point evaluation
   multiset is a $1$-information super-set attaining $L_2(1, 2, 1) = 4 < 6$, no multiset of
   cardinality at most $3$ suffices, and `InformationTheory.stragglerDecoder` recovers concrete
   affine polynomial evaluations under single-straggler erasure.

## Main declarations

* `InformationTheory.IsInformationSuperset`, `InformationTheory.isInformationSuperset_def`,
  `InformationTheory.isInformationSuperset_zero_iff`,
  `InformationTheory.IsInformationSuperset.mono`,
  `InformationTheory.IsInformationSuperset.mono_straggler`,
  `InformationTheory.IsInformationSuperset.reindex`,
  `InformationTheory.isInformationSuperset_reindex_iff`,
  `InformationTheory.IsInformationSuperset.finrank_add_le_card`,
  `InformationTheory.exists_isInformationSuperset_card_eq`.
* `InformationTheory.minInformationSupersetSize`,
  `InformationTheory.minInformationSupersetSize_def`,
  `InformationTheory.exists_isInformationSuperset_card_eq_minInformationSupersetSize`,
  `InformationTheory.minInformationSupersetSize_le`,
  `InformationTheory.minInformationSupersetSize_le_mul_finrank`,
  `InformationTheory.finrank_add_le_minInformationSupersetSize`,
  `InformationTheory.reedMullerMinWorkerCount`, `InformationTheory.reedMullerMinWorkerCount_def`,
  `InformationTheory.reedMullerCode_natCast_ne_bot`,
  `InformationTheory.finrank_add_le_reedMullerMinWorkerCount`,
  `InformationTheory.reedMullerMinWorkerCount_le_mul_finrank`.
* `InformationTheory.affineSubstMvPolynomial`, `InformationTheory.affineSubstMvPolynomial_def`,
  `InformationTheory.eval_affineSubstMvPolynomial`,
  `InformationTheory.totalDegree_affineSubstMvPolynomial_le`,
  `InformationTheory.eval_affineSubstMvPolynomial_mem_reedMullerCode`,
  `InformationTheory.eval_sub_vecMul_mem_reedMullerCode`.
* `InformationTheory.stragglerDecoder`, `InformationTheory.stragglerDecoder_eq_of_mem`,
  `InformationTheory.stragglerDecoder_spec`.
* `InformationTheory.zmodTwoFourWorkerLoc`, `InformationTheory.zmodTwoFourWorkerLoc_def`,
  `InformationTheory.isInformationSet_reedMullerCode_zmod_two_one_two_of_card_three`,
  `InformationTheory.isInformationSuperset_reedMullerCode_zmod_two_one_two`,
  `InformationTheory.reedMullerMinWorkerCount_zmod_two_one_two_one`,
  `InformationTheory.not_isInformationSuperset_reedMullerCode_zmod_two_one_two_of_card_le_three`,
  `InformationTheory.stragglerDecoder_zmod_two_one_two_witness`.
-/

public section

open Finset MvPolynomial Submodule TauCeti
open scoped BigOperators Matrix

namespace InformationTheory

/-! ### 1. Information super-sets and minimum super-set size -/

section InformationSuperset

/-- A finite multiset $T$ of coordinates is an **$S$-information super-set** for a linear code
$C \le F^\iota$ if every submultiset $T' \le T$ with $\lvert T \rvert \le \lvert T' \rvert + S$
contains an information set $J \subseteq \{x \mid x \in T'\}$ for $C$. -/
def IsInformationSuperset {F ι : Type*} [Field F]
    (C : LinearCode F ι) (S : ℕ) (T : Multiset ι) : Prop :=
  ∀ T' ≤ T, T.card ≤ T'.card + S → ∃ J : Set ι, J ⊆ {x | x ∈ T'} ∧ IsInformationSet C J

/-- Definitional characterization of `InformationTheory.IsInformationSuperset`. -/
theorem isInformationSuperset_def {F ι : Type*} [Field F]
    (C : LinearCode F ι) (S : ℕ) (T : Multiset ι) :
    IsInformationSuperset C S T ↔
      ∀ T' ≤ T, T.card ≤ T'.card + S → ∃ J : Set ι, J ⊆ {x | x ∈ T'} ∧ IsInformationSet C J :=
  Iff.rfl

/-- A multiset $T$ is a $0$-information super-set for $C$ if and only if its support contains an
information set for $C$. -/
@[simp, grind =]
theorem isInformationSuperset_zero_iff {F ι : Type*} [Field F]
    (C : LinearCode F ι) (T : Multiset ι) :
    IsInformationSuperset C 0 T ↔ ∃ J : Set ι, J ⊆ {x | x ∈ T} ∧ IsInformationSet C J := by
  refine ⟨fun h ↦ h T le_rfl (by simp), fun ⟨J, hJT, hJ⟩ T' hT' hcard ↦ ?_⟩
  have hEq : T' = T := Multiset.eq_of_le_of_card_le hT' (by simpa using hcard)
  exact ⟨J, hEq ▸ hJT, hJ⟩

/-- Monotonicity of `IsInformationSuperset` in the coordinate multiset: enlarging $T_1 \le T_2$
preserves the $S$-information super-set property. -/
theorem IsInformationSuperset.mono {F ι : Type*} [Field F] {C : LinearCode F ι} {S : ℕ}
    {T₁ T₂ : Multiset ι} (hT₁ : IsInformationSuperset C S T₁) (hle : T₁ ≤ T₂) :
    IsInformationSuperset C S T₂ := by
  classical
  intro T₂' hT₂' hcard
  have hT₁'_le_T₁ : T₂' ∩ T₁ ≤ T₁ := Multiset.inter_le_right
  have hT₁'_le_T₂' : T₂' ∩ T₁ ≤ T₂' := Multiset.inter_le_left
  have hle_add : T₁ ≤ T₂' ∩ T₁ + (T₂ - T₂') := by
    rw [Multiset.le_iff_count]
    intro x
    have hx12 : T₁.count x ≤ T₂.count x := Multiset.le_iff_count.mp hle x
    simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]
    omega
  have hcard_le : T₁.card ≤ (T₂' ∩ T₁).card + (T₂ - T₂').card := by
    simpa [Multiset.card_add] using Multiset.card_le_card hle_add
  have hsdiff_card : (T₂ - T₂').card ≤ S := by
    rw [Multiset.card_sub hT₂']
    omega
  obtain ⟨J, hJ_sub, hJ⟩ :=
    hT₁ (T₂' ∩ T₁) hT₁'_le_T₁ (hcard_le.trans (Nat.add_le_add_left hsdiff_card _))
  exact ⟨J, hJ_sub.trans fun x hx ↦ Multiset.subset_of_le hT₁'_le_T₂' hx, hJ⟩

/-- Monotonicity of `IsInformationSuperset` in the straggler tolerance: every
$S_2$-information super-set is also an $S_1$-information super-set for $S_1 \le S_2$. -/
theorem IsInformationSuperset.mono_straggler {F ι : Type*} [Field F] {C : LinearCode F ι}
    {S₁ S₂ : ℕ} {T : Multiset ι} (hT : IsInformationSuperset C S₂ T) (hle : S₁ ≤ S₂) :
    IsInformationSuperset C S₁ T :=
  fun T' hT' hcard ↦ hT T' hT' (hcard.trans (Nat.add_le_add_left hle _))

/-- Coordinate reindexing along an equivalence `e : κ ≃ ι` preserves `IsInformationSuperset`. -/
theorem IsInformationSuperset.reindex {F ι κ : Type*} [Field F] {C : LinearCode F ι} {S : ℕ}
    {T : Multiset ι} (hT : IsInformationSuperset C S T) (e : κ ≃ ι) :
    IsInformationSuperset (reindex C e) S (T.map e.symm) := by
  intro T₁' hT₁' hcard
  have hmap_le : T₁'.map e ≤ T := by
    have h := Multiset.map_le_map (f := e) hT₁'
    simpa [Multiset.map_map] using h
  have hmap_card : T.card ≤ (T₁'.map e).card + S := by
    simpa [Multiset.card_map] using hcard
  obtain ⟨J, hJ_sub, hJ⟩ := hT (T₁'.map e) hmap_le hmap_card
  refine ⟨e ⁻¹' J, fun y hy ↦ ?_, (isInformationSet_reindex_iff e).mpr hJ⟩
  obtain ⟨y', hy', hyy'⟩ := Multiset.mem_map.mp (hJ_sub hy)
  exact e.injective hyy' ▸ hy'

/-- Being an $S$-information super-set is invariant under coordinate reindexing. -/
theorem isInformationSuperset_reindex_iff {F ι κ : Type*} [Field F]
    (C : LinearCode F ι) (S : ℕ) (T : Multiset ι) (e : κ ≃ ι) :
    IsInformationSuperset (reindex C e) S (T.map e.symm) ↔ IsInformationSuperset C S T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindex e⟩
  have h' := h.reindex e.symm
  have hT : (T.map e.symm).map e.symm.symm = T := by simp [Multiset.map_map]
  simpa [hT] using h'

private lemma not_isInformationSet_empty_of_ne_bot {F ι : Type*} [Field F]
    {C : LinearCode F ι} (hC : C ≠ ⊥) : ¬ IsInformationSet C (∅ : Set ι) := by
  intro h0
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hEq : (⟨x, hx⟩ : C) = 0 := h0.ext fun i ↦ False.elim i.2
  exact hx0 (congrArg Subtype.val hEq)

private lemma exists_multiset_le_card_eq {ι : Type*} (T : Multiset ι) :
    ∀ {m : ℕ}, m ≤ T.card → ∃ T' ≤ T, T'.card = m := by
  induction T using Multiset.induction_on with
  | empty =>
    intro m hm
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    exact ⟨0, le_rfl, rfl⟩
  | cons a T₀ ih =>
    intro m hm
    rw [Multiset.card_cons] at hm
    by_cases hm_le : m ≤ T₀.card
    · obtain ⟨T', hT', hcard⟩ := ih hm_le
      exact ⟨T', hT'.trans (Multiset.le_cons_self T₀ a), hcard⟩
    · have hm_eq : m = T₀.card + 1 := by omega
      subst hm_eq
      exact ⟨a ::ₘ T₀, le_rfl, Multiset.card_cons a T₀⟩

/-- Dimension lower bound: if $C \neq \perp$ and $T$ is an $S$-information super-set for $C$,
then $\dim_F C + S \le \lvert T \rvert$. -/
theorem IsInformationSuperset.finrank_add_le_card {F ι : Type*} [Field F] [Finite ι]
    {C : LinearCode F ι} {S : ℕ} {T : Multiset ι}
    (hT : IsInformationSuperset C S T) (hC : C ≠ ⊥) :
    Module.finrank F C + S ≤ T.card := by
  classical
  have hS_le : S ≤ T.card := by
    by_contra hlt
    have hTS : T.card ≤ (0 : Multiset ι).card + S := by simp; omega
    obtain ⟨J, hJ_sub, hJ⟩ := hT 0 (Multiset.zero_le T) hTS
    have hJ_empty : J = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by simpa using hJ_sub hx
    exact not_isInformationSet_empty_of_ne_bot hC (hJ_empty ▸ hJ)
  obtain ⟨T', hT'_le, hT'_card⟩ := exists_multiset_le_card_eq T (Nat.sub_le T.card S)
  have hcard : T.card ≤ T'.card + S := by omega
  obtain ⟨J, hJ_sub, hJ⟩ := hT T' hT'_le hcard
  have hJ_finrank : J.ncard = Module.finrank F C := hJ.ncard_eq_finrank
  have hJ_le_toFinset : J.ncard ≤ T'.toFinset.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun x hx ↦ Multiset.mem_toFinset.mpr (hJ_sub hx)
  have htoFinset_le : T'.toFinset.card ≤ T'.card := Multiset.toFinset_card_le T'
  omega

/-- Replication upper bound: replicating a finite information set of $C$ with multiplicity $S + 1$
produces an $S$-information super-set of cardinality $(S + 1) \dim_F C$. -/
theorem exists_isInformationSuperset_card_eq {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι) (S : ℕ) :
    ∃ T : Multiset ι, IsInformationSuperset C S T ∧ T.card = (S + 1) * Module.finrank F C := by
  classical
  obtain ⟨J, hJ_fin, hJ⟩ := exists_isInformationSet C
  let J₀ : Finset ι := hJ_fin.toFinset
  have hJ₀_coe : (J₀ : Set ι) = J := hJ_fin.coe_toFinset
  have hJ₀_card : J₀.card = Module.finrank F C := by
    rw [← Set.ncard_coe_finset, hJ₀_coe, hJ.ncard_eq_finrank]
  refine ⟨(S + 1) • J₀.val, fun T' hT' hcard ↦ ?_, ?_⟩
  · refine ⟨J, fun x hx ↦ ?_, hJ⟩
    have hx₀ : x ∈ J₀ := by simpa [J₀, hJ_fin.mem_toFinset] using hx
    by_contra hxT'
    have hcount0 : T'.count x = 0 := Multiset.count_eq_zero.mpr hxT'
    have hle_rep : T' + Multiset.replicate (S + 1) x ≤ (S + 1) • J₀.val := by
      rw [Multiset.le_iff_count]
      intro y
      simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_nsmul]
      by_cases hyx : x = y
      · subst hyx
        have hJ_count : J₀.val.count x = 1 :=
          Multiset.count_eq_one_of_mem J₀.nodup (Finset.mem_val.mpr hx₀)
        rw [ite_eq_left rfl, hJ_count, mul_one]
        omega
      · have hy_le : T'.count y ≤ ((S + 1) • J₀.val).count y :=
          Multiset.le_iff_count.mp hT' y
        simp only [Multiset.count_nsmul] at hy_le
        simp [hyx, hy_le]
    have hcard_rep := Multiset.card_le_card hle_rep
    simp only [Multiset.card_add, Multiset.card_replicate] at hcard_rep
    omega
  · simp [Multiset.card_nsmul, hJ₀_card]

/-- The **minimum $S$-information super-set size** $L(C, S)$ of a linear code $C \le F^\iota$,
defined as the least cardinality of an $S$-information super-set for $C$. -/
@[expose]
noncomputable def minInformationSupersetSize {F ι : Type*} [Field F]
    (C : LinearCode F ι) (S : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ T : Multiset ι, IsInformationSuperset C S T ∧ T.card = n}

/-- Definitional formula for `InformationTheory.minInformationSupersetSize`. -/
theorem minInformationSupersetSize_def {F ι : Type*} [Field F]
    (C : LinearCode F ι) (S : ℕ) :
    minInformationSupersetSize C S =
      sInf {n : ℕ | ∃ T : Multiset ι, IsInformationSuperset C S T ∧ T.card = n} :=
  rfl

/-- Attainment of `minInformationSupersetSize`: when $\iota$ is finite, there exists an
$S$-information super-set for $C$ of cardinality `minInformationSupersetSize C S`. -/
theorem exists_isInformationSuperset_card_eq_minInformationSupersetSize
    {F ι : Type*} [Field F] [Finite ι] (C : LinearCode F ι) (S : ℕ) :
    ∃ T : Multiset ι, IsInformationSuperset C S T ∧ T.card = minInformationSupersetSize C S := by
  obtain ⟨T₀, hT₀, _⟩ := exists_isInformationSuperset_card_eq C S
  have hne : {n : ℕ | ∃ T : Multiset ι, IsInformationSuperset C S T ∧ T.card = n}.Nonempty :=
    ⟨T₀.card, T₀, hT₀, rfl⟩
  exact Nat.sInf_mem hne

/-- Any $S$-information super-set $T$ for $C$ bounds `minInformationSupersetSize C S` from above by
`T.card`. -/
theorem minInformationSupersetSize_le {F ι : Type*} [Field F]
    {C : LinearCode F ι} {S : ℕ} {T : Multiset ι} (hT : IsInformationSuperset C S T) :
    minInformationSupersetSize C S ≤ T.card :=
  Nat.sInf_le ⟨T, hT, rfl⟩

/-- Replication upper bound on `minInformationSupersetSize`:
$L(C, S) \le (S + 1) \dim_F C$ whenever $\iota$ is finite. -/
theorem minInformationSupersetSize_le_mul_finrank {F ι : Type*} [Field F] [Finite ι]
    (C : LinearCode F ι) (S : ℕ) :
    minInformationSupersetSize C S ≤ (S + 1) * Module.finrank F C := by
  obtain ⟨T, hT, hcard⟩ := exists_isInformationSuperset_card_eq C S
  exact (minInformationSupersetSize_le hT).trans_eq hcard

/-- Dimension lower bound on `minInformationSupersetSize`:
$\dim_F C + S \le L(C, S)$ whenever $\iota$ is finite and $C \neq \perp$. -/
theorem finrank_add_le_minInformationSupersetSize {F ι : Type*} [Field F] [Finite ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥) (S : ℕ) :
    Module.finrank F C + S ≤ minInformationSupersetSize C S := by
  obtain ⟨T, hT, hcard⟩ := exists_isInformationSuperset_card_eq_minInformationSupersetSize C S
  exact hcard ▸ hT.finrank_add_le_card hC

/-- The **minimum Reed--Muller worker count** $L_q(d, m, S) = L(\mathcal{R}_q(d, m), S)$ over a
finite field $F$. -/
@[expose]
noncomputable def reedMullerMinWorkerCount (F : Type*) [Field F] [Fintype F]
    (d m S : ℕ) : ℕ :=
  minInformationSupersetSize (reedMullerCode F (d : ℤ) m) S

/-- Definitional formula for `InformationTheory.reedMullerMinWorkerCount`. -/
theorem reedMullerMinWorkerCount_def (F : Type*) [Field F] [Fintype F] (d m S : ℕ) :
    reedMullerMinWorkerCount F d m S = minInformationSupersetSize (reedMullerCode F (d : ℤ) m) S :=
  rfl

/-- For every nonnegative degree order $d \in \mathbb{N}$, the generalized Reed--Muller code
`reedMullerCode F (d : ℤ) m` contains the nonzero constant function `1` and hence is nontrivial. -/
theorem reedMullerCode_natCast_ne_bot (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    reedMullerCode F (d : ℤ) m ≠ ⊥ := by
  intro hbot
  have hmem : monomialFun F (0 : Fin m → ℕ) ∈ reedMullerCode F (d : ℤ) m := by
    refine monomialFun_mem_reedMullerCode F (mem_reducedExponents_iff.mpr fun _ ↦ Fintype.card_pos)
      ?_
    simp
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 : (1 : F) = 0 := by
    simpa [monomialFun_zero] using congrFun hmem (fun _ ↦ 0)
  exact one_ne_zero h1

/-- Dimension lower bound on `reedMullerMinWorkerCount`:
$\dim_F \mathcal{R}_q(d, m) + S \le L_q(d, m, S)$. -/
theorem finrank_add_le_reedMullerMinWorkerCount (F : Type*) [Field F] [Fintype F] (d m S : ℕ) :
    Module.finrank F (reedMullerCode F (d : ℤ) m) + S ≤ reedMullerMinWorkerCount F d m S :=
  finrank_add_le_minInformationSupersetSize (reedMullerCode_natCast_ne_bot F d m) S

/-- Replication upper bound on `reedMullerMinWorkerCount`:
$L_q(d, m, S) \le (S + 1) \dim_F \mathcal{R}_q(d, m)$. -/
theorem reedMullerMinWorkerCount_le_mul_finrank (F : Type*) [Field F] [Fintype F] (d m S : ℕ) :
    reedMullerMinWorkerCount F d m S ≤ (S + 1) * Module.finrank F (reedMullerCode F (d : ℤ) m) :=
  minInformationSupersetSize_le_mul_finrank (reedMullerCode F (d : ℤ) m) S

end InformationSuperset

/-! ### 2. Affine substitution on multivariate polynomials and Reed--Muller membership -/

section AffineSubstitution

/-- Affine-linear substitution $f\bigl(\tilde{x}_1 - \sum_i T_i G_{i,1}, \dots,
\tilde{x}_n - \sum_i T_i G_{i,n}\bigr) \in F[T_1, \dots, T_m]$ of a multivariate polynomial
$f \in F[X_1, \dots, X_n]$ along an evaluation point $\tilde{x} \in F^n$ and matrix
$G \in F^{m \times n}$. -/
@[expose]
noncomputable def affineSubstMvPolynomial {F : Type*} [CommRing F] {m n : ℕ}
    (f : MvPolynomial (Fin n) F) (xTilde : Fin n → F) (G : Matrix (Fin m) (Fin n) F) :
    MvPolynomial (Fin m) F :=
  MvPolynomial.aeval
    (fun j : Fin n ↦ MvPolynomial.C (xTilde j) - ∑ i : Fin m, G i j • MvPolynomial.X i) f

/-- Definitional formula for `InformationTheory.affineSubstMvPolynomial`. -/
theorem affineSubstMvPolynomial_def {F : Type*} [CommRing F] {m n : ℕ}
    (f : MvPolynomial (Fin n) F) (xTilde : Fin n → F) (G : Matrix (Fin m) (Fin n) F) :
    affineSubstMvPolynomial f xTilde G =
      MvPolynomial.aeval
        (fun j : Fin n ↦ MvPolynomial.C (xTilde j) - ∑ i : Fin m, G i j • MvPolynomial.X i) f :=
  rfl

/-- Evaluating `affineSubstMvPolynomial f xTilde G` at `t : Fin m → F` equals evaluating `f` at
`xTilde - t ᵥ* G`. -/
@[simp, grind =]
theorem eval_affineSubstMvPolynomial {F : Type*} [CommRing F] {m n : ℕ}
    (f : MvPolynomial (Fin n) F) (xTilde : Fin n → F) (G : Matrix (Fin m) (Fin n) F)
    (t : Fin m → F) :
    MvPolynomial.eval t (affineSubstMvPolynomial f xTilde G) =
      MvPolynomial.eval (xTilde - t ᵥ* G) f := by
  rw [affineSubstMvPolynomial_def]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at hp ⊢
    rw [hp]
    congr 1
    simp [MvPolynomial.smul_eval, Matrix.vecMul, dotProduct, mul_comm]

private lemma totalDegree_X_le_one {F : Type*} [CommSemiring F] {m : ℕ} (i : Fin m) :
    (MvPolynomial.X i : MvPolynomial (Fin m) F).totalDegree ≤ 1 := by
  simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single i 1) (1 : F)

/-- Affine-linear substitution does not increase total degree:
`(affineSubstMvPolynomial f xTilde G).totalDegree ≤ f.totalDegree`. -/
theorem totalDegree_affineSubstMvPolynomial_le {F : Type*} [CommRing F] {m n : ℕ}
    (f : MvPolynomial (Fin n) F) (xTilde : Fin n → F) (G : Matrix (Fin m) (Fin n) F) :
    (affineSubstMvPolynomial f xTilde G).totalDegree ≤ f.totalDegree := by
  classical
  let L : Fin n → MvPolynomial (Fin m) F :=
    fun j ↦ MvPolynomial.C (xTilde j) - ∑ i : Fin m, G i j • MvPolynomial.X i
  have hL : ∀ j : Fin n, (L j).totalDegree ≤ 1 := by
    intro j
    dsimp only [L]
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    rw [← neg_one_smul F, MvPolynomial.smul_eq_C_mul]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    rw [MvPolynomial.smul_eq_C_mul]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using totalDegree_X_le_one i)
  conv_lhs => rw [affineSubstMvPolynomial_def, f.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (d.prod fun j e ↦ L j ^ e).totalDegree ≤ d.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (MvPolynomial.totalDegree_finsetProd d.support _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    exact (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left _ (hL j))
  exact hprod.trans (MvPolynomial.le_totalDegree hd)

/-- For any polynomial $f$ of total degree at most $d$, the evaluation vector of
`affineSubstMvPolynomial f xTilde G` across $F^m$ belongs to `reedMullerCode F (d : ℤ) m`. -/
theorem eval_affineSubstMvPolynomial_mem_reedMullerCode {F : Type*} [Field F] [Fintype F]
    {m n d : ℕ} {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d)
    (xTilde : Fin n → F) (G : Matrix (Fin m) (Fin n) F) :
    (fun t : Fin m → F ↦ MvPolynomial.eval t (affineSubstMvPolynomial f xTilde G)) ∈
      reedMullerCode F (d : ℤ) m := by
  have hfn : (fun t : Fin m → F ↦ MvPolynomial.eval t (affineSubstMvPolynomial f xTilde G)) =
      evalFuncLinearMap F m (affineSubstMvPolynomial f xTilde G) := by
    ext t
    rw [evalFuncLinearMap_apply]
  rw [hfn]
  exact eval_mem_reedMullerCode_of_totalDegree_le F
    ((totalDegree_affineSubstMvPolynomial_le f xTilde G).trans hf)

/-- For any polynomial $f$ of total degree at most $d$, the affine evaluation map
$t \mapsto f(\tilde{x} - t G)$ on $F^m$ belongs to `reedMullerCode F (d : ℤ) m`. -/
theorem eval_sub_vecMul_mem_reedMullerCode {F : Type*} [Field F] [Fintype F]
    {m n d : ℕ} {f : MvPolynomial (Fin n) F} (hf : f.totalDegree ≤ d)
    (xTilde : Fin n → F) (G : Matrix (Fin m) (Fin n) F) :
    (fun t : Fin m → F ↦ MvPolynomial.eval (xTilde - t ᵥ* G) f) ∈
      reedMullerCode F (d : ℤ) m := by
  simpa only [← eval_affineSubstMvPolynomial] using
    eval_affineSubstMvPolynomial_mem_reedMullerCode hf xTilde G

end AffineSubstitution

/-! ### 3. Straggler-resilient Reed--Muller decoder -/

section StragglerDecoder

private lemma exists_infoSet_and_section {F : Type*} [Field F] [Fintype F] {m d S N : ℕ}
    (τ : Fin N → (Fin m → F))
    (hT : IsInformationSuperset (reedMullerCode F (d : ℤ) m) S (Finset.univ.val.map τ))
    (B : Finset (Fin N)) (hB : #B ≤ S) :
    ∃ J : Set (Fin m → F), IsInformationSet (reedMullerCode F (d : ℤ) m) J ∧
      ∃ σ : J → {w : Fin N // w ∉ B}, ∀ t : J, τ (σ t).1 = t.1 := by
  let A : Finset (Fin N) := Finset.univ \ B
  let T' : Multiset (Fin m → F) := A.val.map τ
  have hT'_le : T' ≤ Finset.univ.val.map τ :=
    Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ A))
  have hcard_T : (Finset.univ.val.map τ).card = N := by
    simp
  have hcard_T' : T'.card = N - #B := by
    simp [T', A]
  have hcard : (Finset.univ.val.map τ).card ≤ T'.card + S := by
    omega
  obtain ⟨J, hJ_sub, hJ⟩ := hT T' hT'_le hcard
  have hsec : ∀ t : J, ∃ w : {w : Fin N // w ∉ B}, τ w.1 = t.1 := by
    intro t
    obtain ⟨w, hwA, hτw⟩ := Multiset.mem_map.mp (hJ_sub t.2)
    have hwB : w ∉ B := (Finset.mem_sdiff.mp (Finset.mem_val.mp hwA)).2
    exact ⟨⟨w, hwB⟩, hτw⟩
  exact ⟨J, hJ, fun t ↦ (hsec t).choose, fun t ↦ (hsec t).choose_spec⟩

/-- Explicit $F$-linear straggler decoder $\Delta_B \colon F^{B^c} \to F^{F^m}$ associated with an
$S$-information super-set $\mathcal{T} = [\tau(w) : w \in \mathrm{Fin}\, N]$ for
$\mathcal{R}_q(d, m)$ and a straggler set $B$ of cardinality at most $S$. It restricts surviving
worker outputs along a section into an information set $J \subseteq \tau(B^c)$ and applies the
systematic encoder `hJ.equiv.symm`. -/
noncomputable def stragglerDecoder {F : Type*} [Field F] [Fintype F] {m d S N : ℕ}
    (τ : Fin N → (Fin m → F))
    (hT : IsInformationSuperset (reedMullerCode F (d : ℤ) m) S (Finset.univ.val.map τ))
    (B : Finset (Fin N)) (hB : #B ≤ S) :
    ({w : Fin N // w ∉ B} → F) →ₗ[F] ((Fin m → F) → F) :=
  let hex := exists_infoSet_and_section τ hT B hB
  let hJ := hex.choose_spec.1
  let σ := hex.choose_spec.2.choose
  (reedMullerCode F (d : ℤ) m).subtype.comp
    (hJ.equiv.symm.toLinearMap.comp (LinearMap.funLeft F F σ))

/-- Any codeword $c \in \mathcal{R}_q(d, m)$ is recovered identically by `stragglerDecoder` from
its evaluations on the surviving workers $B^c$. -/
theorem stragglerDecoder_eq_of_mem {F : Type*} [Field F] [Fintype F] {m d S N : ℕ}
    (τ : Fin N → (Fin m → F))
    (hT : IsInformationSuperset (reedMullerCode F (d : ℤ) m) S (Finset.univ.val.map τ))
    (B : Finset (Fin N)) (hB : #B ≤ S)
    {c : (Fin m → F) → F} (hc : c ∈ reedMullerCode F (d : ℤ) m) :
    stragglerDecoder τ hT B hB (fun w ↦ c (τ w.1)) = c := by
  dsimp only [stragglerDecoder]
  set hex := exists_infoSet_and_section τ hT B hB
  set J := hex.choose
  set _hJ := hex.choose_spec.1
  set σ := hex.choose_spec.2.choose
  have hσ : ∀ t : J, τ (σ t).1 = t.1 := hex.choose_spec.2.choose_spec
  have hmsg : LinearMap.funLeft F F σ (fun w ↦ c (τ w.1)) = _hJ.equiv ⟨c, hc⟩ := by
    ext t
    simp [LinearMap.funLeft_apply, hσ t, IsInformationSet.equiv_apply]
  change ((_hJ.equiv.symm (LinearMap.funLeft F F σ (fun w ↦ c (τ w.1))) :
    reedMullerCode F (d : ℤ) m) : (Fin m → F) → F) = c
  rw [hmsg, _hJ.equiv.symm_apply_apply]

/-- **Straggler-resilient affine polynomial recovery**: for every $f \in F[X_1, \dots, X_n]$ of
total degree at most $d$, every $G \in F^{m \times n}$, $x \in F^n$, and $k \in F^m$,
`stragglerDecoder` recovers $f(x)$ from the surviving worker evaluations
$w \mapsto f((x + k G) - \tau(w) G)$. -/
theorem stragglerDecoder_spec {F : Type*} [Field F] [Fintype F] {m d S N : ℕ}
    (τ : Fin N → (Fin m → F))
    (hT : IsInformationSuperset (reedMullerCode F (d : ℤ) m) S (Finset.univ.val.map τ))
    (B : Finset (Fin N)) (hB : #B ≤ S)
    {n : ℕ} (f : MvPolynomial (Fin n) F) (hf : f.totalDegree ≤ d)
    (G : Matrix (Fin m) (Fin n) F) (x : Fin n → F) (k : Fin m → F) :
    stragglerDecoder τ hT B hB (fun w ↦ MvPolynomial.eval ((x + k ᵥ* G) - τ w.1 ᵥ* G) f) k =
      MvPolynomial.eval x f := by
  have hmem : (fun t : Fin m → F ↦ MvPolynomial.eval ((x + k ᵥ* G) - t ᵥ* G) f) ∈
      reedMullerCode F (d : ℤ) m :=
    eval_sub_vecMul_mem_reedMullerCode hf (x + k ᵥ* G) G
  have hrec := stragglerDecoder_eq_of_mem τ hT B hB hmem
  have hk := congrFun hrec k
  simpa using hk

end StragglerDecoder

/-! ### 4. Concrete non-vacuity witnesses on `ZMod 2` (`m = 2`, `d = 1`, `S = 1`) -/

section Witnesses

/-- Concrete enumeration of the four points of $\mathbb{F}_2^2$ indexed by `Fin 4`. -/
@[expose]
def zmodTwoFourWorkerLoc : Fin 4 → (Fin 2 → ZMod 2) :=
  fun i j ↦ if j = 0 then ((i.1 % 2 : ℕ) : ZMod 2) else ((i.1 / 2 : ℕ) : ZMod 2)

/-- Definitional formula for `InformationTheory.zmodTwoFourWorkerLoc`. -/
theorem zmodTwoFourWorkerLoc_def (i : Fin 4) (j : Fin 2) :
    zmodTwoFourWorkerLoc i j =
      if j = 0 then ((i.1 % 2 : ℕ) : ZMod 2) else ((i.1 / 2 : ℕ) : ZMod 2) :=
  rfl

private lemma zmodTwoFourWorkerLoc_injective : Function.Injective zmodTwoFourWorkerLoc := by
  decide

private lemma sum_univ_eq_zero_of_mem_reedMullerCode_zmod_two_one_two
    {c : (Fin 2 → ZMod 2) → ZMod 2} (hc : c ∈ reedMullerCode (ZMod 2) 1 2) :
    ∑ p : Fin 2 → ZMod 2, c p = 0 := by
  rw [reedMullerCode_def] at hc
  refine Submodule.span_induction ?_ (by simp)
    (fun f g _ _ hf hg ↦ by simp [Finset.sum_add_distrib, hf, hg])
    (fun a f _ hf ↦ by simp [← Finset.mul_sum, hf]) hc
  rintro _ ⟨i, hi, rfl⟩
  rcases mem_reducedExponentsLE_iff.mp hi with ⟨hlt, hsum⟩
  have h0 : i 0 < 2 := by simpa using hlt 0
  have h1 : i 1 < 2 := by simpa using hlt 1
  rw [← Nat.cast_sum] at hsum
  have hsum' : i 0 + i 1 ≤ 1 := by simpa [Fin.sum_univ_two] using Int.ofNat_le.mp hsum
  have h0_cases : i 0 = 0 ∨ i 0 = 1 := by omega
  have h1_cases : i 1 = 0 ∨ i 1 = 1 := by omega
  rcases h0_cases with h0v | h0v <;> rcases h1_cases with h1v | h1v
  · have hi_eq : i = fun _ ↦ 0 := by
      ext k
      match k with
      | ⟨0, _⟩ => exact h0v
      | ⟨1, _⟩ => exact h1v
    rw [hi_eq]
    simp only [monomialFun_apply]
    decide
  · have hi_eq : i = fun k ↦ if k = 0 then 0 else 1 := by
      ext k
      match k with
      | ⟨0, _⟩ => exact h0v
      | ⟨1, _⟩ => exact h1v
    rw [hi_eq]
    simp only [monomialFun_apply]
    decide
  · have hi_eq : i = fun k ↦ if k = 0 then 1 else 0 := by
      ext k
      match k with
      | ⟨0, _⟩ => exact h0v
      | ⟨1, _⟩ => exact h1v
    rw [hi_eq]
    simp only [monomialFun_apply]
    decide
  · omega

/-- Over $\mathbb{F}_2$ in $m = 2$ variables, every $3$-element subset of $\mathbb{F}_2^2$ is an
information set for `reedMullerCode (ZMod 2) 1 2`. -/
theorem isInformationSet_reedMullerCode_zmod_two_one_two_of_card_three
    {s : Finset (Fin 2 → ZMod 2)} (hs : s.card = 3) :
    IsInformationSet (reedMullerCode (ZMod 2) 1 2) (s : Set (Fin 2 → ZMod 2)) := by
  rw [isInformationSet_def]
  let res : reedMullerCode (ZMod 2) 1 2 →ₗ[ZMod 2] (s → ZMod 2) :=
    (LinearMap.funLeft (ZMod 2) (ZMod 2) (Subtype.val : s → (Fin 2 → ZMod 2))).domRestrict
      (reedMullerCode (ZMod 2) 1 2)
  have hfinrank : Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) 1 2) =
      Module.finrank (ZMod 2) (s → ZMod 2) := by
    rw [finrank_reedMullerCode_zmod_two_one_two, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, hs]
  have hinj : Function.Injective res := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hcs : ∀ p ∈ s, c.1 p = 0 := fun p hp ↦ congrFun hc ⟨p, hp⟩
    have hsdiff_card : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, hs]
      decide
    obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp hsdiff_card
    have hsum : ∑ p : Fin 2 → ZMod 2, c.1 p = 0 :=
      sum_univ_eq_zero_of_mem_reedMullerCode_zmod_two_one_two c.2
    rw [← Finset.sum_sdiff (Finset.subset_univ s), hp₀, Finset.sum_singleton,
      Finset.sum_eq_zero hcs, add_zero] at hsum
    ext p
    by_cases hp : p ∈ s
    · exact hcs p hp
    · have hp_mem : p ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
      rw [hp₀, Finset.mem_singleton] at hp_mem
      simpa [hp_mem] using hsum
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj⟩

/-- Over $\mathbb{F}_2$, the $4$-point evaluation multiset
`Finset.univ.val.map zmodTwoFourWorkerLoc` is a $1$-information super-set for
`reedMullerCode (ZMod 2) 1 2`. -/
theorem isInformationSuperset_reedMullerCode_zmod_two_one_two :
    IsInformationSuperset (reedMullerCode (ZMod 2) 1 2) 1
      (Finset.univ.val.map zmodTwoFourWorkerLoc) := by
  intro T' hT' hcard
  have hcard4 : (Finset.univ.val.map zmodTwoFourWorkerLoc).card = 4 := by simp
  have hT'_ge : 3 ≤ T'.card := by omega
  have hnodup : T'.Nodup :=
    Multiset.nodup_of_le hT'
      (Multiset.Nodup.map zmodTwoFourWorkerLoc_injective Finset.univ.nodup)
  have hfin_ge : 3 ≤ T'.toFinset.card := by
    rwa [Multiset.toFinset_card_of_nodup hnodup]
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hfin_ge
  refine ⟨(s : Set (Fin 2 → ZMod 2)), fun p hp ↦ Multiset.mem_toFinset.mp (hs_sub hp), ?_⟩
  exact isInformationSet_reedMullerCode_zmod_two_one_two_of_card_three hs_card

/-- Exact worker complexity for $\mathcal{R}_2(1, 2)$ with $S = 1$ straggler:
`reedMullerMinWorkerCount (ZMod 2) 1 2 1 = 4` (attaining the dimension lower bound $3 + 1 = 4$,
strictly below the replication upper bound $(1 + 1) \cdot 3 = 6$). -/
theorem reedMullerMinWorkerCount_zmod_two_one_two_one :
    reedMullerMinWorkerCount (ZMod 2) 1 2 1 = 4 := by
  have hle : reedMullerMinWorkerCount (ZMod 2) 1 2 1 ≤ 4 := by
    rw [reedMullerMinWorkerCount_def]
    have hle' := minInformationSupersetSize_le isInformationSuperset_reedMullerCode_zmod_two_one_two
    exact hle'.trans (by simp)
  have hge : 4 ≤ reedMullerMinWorkerCount (ZMod 2) 1 2 1 := by
    have hdim := finrank_add_le_reedMullerMinWorkerCount (ZMod 2) 1 2 1
    rw [Nat.cast_one, finrank_reedMullerCode_zmod_two_one_two] at hdim
    omega
  omega

/-- Sharpness witness over $\mathbb{F}_2$: no multiset of cardinality at most $3$ is a
$1$-information super-set for `reedMullerCode (ZMod 2) 1 2`. -/
theorem not_isInformationSuperset_reedMullerCode_zmod_two_one_two_of_card_le_three
    {T : Multiset (Fin 2 → ZMod 2)} (hT_card : T.card ≤ 3) :
    ¬ IsInformationSuperset (reedMullerCode (ZMod 2) 1 2) 1 T := by
  intro hT
  have hdim := hT.finrank_add_le_card (reedMullerCode_natCast_ne_bot (ZMod 2) 1 2)
  rw [finrank_reedMullerCode_zmod_two_one_two] at hdim
  omega

/-- Concrete non-vacuity witness for `stragglerDecoder` on `ZMod 2` (`m = 2`, `d = 1`, `S = 1`,
`N = 4`), recovering the evaluation of $X_0 + X_1$ under erasure of worker `0`. -/
theorem stragglerDecoder_zmod_two_one_two_witness
    (G : Matrix (Fin 2) (Fin 2) (ZMod 2)) (x k : Fin 2 → ZMod 2) :
    let f : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 + MvPolynomial.X 1
    let B : Finset (Fin 4) := {0}
    stragglerDecoder zmodTwoFourWorkerLoc isInformationSuperset_reedMullerCode_zmod_two_one_two
      B (by decide) (fun w ↦ MvPolynomial.eval ((x + k ᵥ* G) - zmodTwoFourWorkerLoc w.1 ᵥ* G) f)
      k = MvPolynomial.eval x f := by
  intro f B
  have hf : f.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact totalDegree_X_le_one 0
    · exact totalDegree_X_le_one 1
  exact stragglerDecoder_spec zmodTwoFourWorkerLoc
    isInformationSuperset_reedMullerCode_zmod_two_one_two B (by decide) f hf G x k

end Witnesses

end InformationTheory
