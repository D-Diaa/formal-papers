module

public import PaperLib.Analysis.Analytic.MultivariateLeibniz
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.Combinatorics.Enumerative.MultivariateFaaDiBruno.ConstantineSavits

/-!
# Multivariate Faà di Bruno Formula and Touchard Polynomial Weight Identity

This module establishes the multivariate Faà di Bruno formula for higher coordinate partial
derivatives of smooth compositions between finite-dimensional coordinate spaces over real or
complex normed fields (`[NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]`), together with the
Touchard polynomial identity for Constantine--Savits factorial weights, under standard Lean axioms
(Constantine and Savits, *Trans. Amer. Math. Soc.* 348 (1996), 503--520):

* **Multivariate Faà di Bruno Formula**: `MultiIndex.partialDerivVec_comp_faaTables` expands
  `partialDerivVec 𝕜 α (f ∘ g) x` over multiplicity tables `M ∈ faaTables α m`, while
  `MultiIndex.partialDerivVec_comp_constantineSavits` and
  `MultiIndex.partialDerivVec_comp_constantineSavits_scalar` transport the expansion across the
  support-sorting bijection to rectangular Constantine--Savits block partitions.
* **Touchard Polynomial Weight Identity and Rectangular Sharpness Witness**:
  `MultiIndex.sum_constantineSavits_eq_touchardBellPoly`,
  `MultiIndex.sum_constantineSavits_eq_touchardBellPoly_rat`, and
  `MultiIndex.sum_constantineSavits_eq_touchardBellPoly_algebra` evaluate the total
  Constantine--Savits factorial weight sum to `Combinatorics.touchardBellPoly α.degree m`, and
  `MultiIndex.exists_rectangular_constantineSavits_witness` exhibits a rectangular (`k = 2`,
  `m = 1`) mixed-partial witness demonstrating sharpness of the `Fin α.degree` block-index length
  and active threshold range.

## Main declarations

* `MultiIndex.partialDerivVec_comp_faaTables`,
  `MultiIndex.partialDerivVec_comp_constantineSavits`,
  `MultiIndex.partialDerivVec_comp_constantineSavits_scalar`.
* `MultiIndex.sum_constantineSavits_eq_touchardBellPoly`,
  `MultiIndex.sum_constantineSavits_eq_touchardBellPoly_rat`,
  `MultiIndex.sum_constantineSavits_eq_touchardBellPoly_algebra`.
* `MultiIndex.exists_rectangular_constantineSavits_witness`.
-/

@[expose] public section

open Finset Function Topology
open scoped ContDiff

namespace MultiIndex

open PaperLib.MultiIndex

/-! ### Multivariate Faà di Bruno Formula -/

section FaaDiBruno

private lemma hasFDerivAt_partialDerivVec {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {d : ℕ}
    {h : (Fin d → 𝕜) → F} {x : Fin d → 𝕜} (γ : MultiIndex d)
    (hh : ContDiffAt 𝕜 (γ.degree + 1 : ℕ) h x) :
    HasFDerivAt (partialDerivVec 𝕜 γ h) (fderiv 𝕜 (partialDerivVec 𝕜 γ h) x) x :=
  (((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin γ.degree ↦ Fin d → 𝕜) F
    (fun k ↦ Pi.single (γ.coordFun k) 1)).contDiff.contDiffAt.comp x
    (hh.iteratedFDeriv_right (m := (1 : ℕ)) (by norm_cast; omega))).differentiableAt
      one_ne_zero).hasFDerivAt

private lemma degree_sum_nsmul {k : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℕ)
    (v : ι → MultiIndex k) :
    (∑ a ∈ s, c a • v a).degree = ∑ a ∈ s, c a * (v a).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [sum_insert hat, degree_add, ih, sum_insert hat]
    congr 1
    simp [degree_def, mul_sum]

private lemma hasFDerivAt_finset_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {u : ι → E → 𝕜} {u' : ι → E →L[𝕜] 𝕜} {x : E}
    (hu : ∀ a ∈ s, HasFDerivAt (u a) (u' a) x) :
    HasFDerivAt (fun y ↦ ∏ a ∈ s, u a y)
      (∑ a ∈ s, (∏ b ∈ s.erase a, u b x) • u' a) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasFDerivAt_const (1 : 𝕜) x
  | @insert a t hat ih =>
    have hmul := (hu a (mem_insert_self a t)).fun_mul
      (ih fun b hb ↦ hu b (mem_insert_of_mem hb))
    have hfun : (fun y ↦ u a y * ∏ b ∈ t, u b y) = fun y ↦ ∏ b ∈ insert a t, u b y := by
      ext y; rw [prod_insert hat]
    have hder : u a x • (∑ b ∈ t, (∏ c ∈ t.erase b, u c x) • u' b) +
        (∏ b ∈ t, u b x) • u' a =
        ∑ b ∈ insert a t, (∏ c ∈ (insert a t).erase b, u c x) • u' b := by
      rw [sum_insert hat, erase_insert hat, add_comm, smul_sum]
      congr 1
      refine sum_congr rfl fun b hb ↦ ?_
      have hab : b ≠ a := ne_of_mem_of_not_mem hb hat
      have hnot : a ∉ t.erase b := fun h ↦ hat (mem_of_mem_erase h)
      rw [erase_insert_of_ne hab.symm, prod_insert hnot, mul_smul]
    rwa [← hfun, ← hder]

private noncomputable def tableFactor {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k : ℕ}
    (h : (Fin k → 𝕜) → 𝕜) (γ : MultiIndex k) (r : ℕ) (x : Fin k → 𝕜) : 𝕜 :=
  (partialDerivVec 𝕜 γ h x / (γ.factorial : 𝕜)) ^ r / (r.factorial : 𝕜)

private noncomputable def tableWeight {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k m : ℕ}
    (S : Finset (MultiIndex k)) (M : MultiIndex k → MultiIndex m)
    (g : (Fin k → 𝕜) → (Fin m → 𝕜)) (x : Fin k → 𝕜) : 𝕜 :=
  ∏ p ∈ S ×ˢ (univ : Finset (Fin m)), tableFactor (fun y ↦ g y p.2) p.1 (M p.1 p.2) x

private lemma tableWeight_eq_prod_monomial {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k m : ℕ}
    (S : Finset (MultiIndex k)) (M : MultiIndex k → MultiIndex m)
    (g : (Fin k → 𝕜) → (Fin m → 𝕜)) (x : Fin k → 𝕜) :
    tableWeight S M g x =
      ∏ γ ∈ S,
        monomial (fun c ↦ partialDerivVec 𝕜 γ (fun y ↦ g y c) x) (M γ) /
          (((M γ).factorial : 𝕜) * ((γ.factorial : 𝕜) ^ (M γ).degree)) := by
  rw [tableWeight, prod_product]
  refine prod_congr rfl fun γ _ ↦ ?_
  simp only [tableFactor, div_pow, div_div, prod_div_distrib, prod_mul_distrib,
    monomial_def, factorial_def, degree_def, Nat.cast_prod, prod_pow_eq_pow_sum]
  ring_nf

private lemma tableWeight_subset {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k m : ℕ}
    {S₁ S₂ : Finset (MultiIndex k)} (hsub : S₁ ⊆ S₂) {M : MultiIndex k → MultiIndex m}
    (hzero : ∀ γ ∈ S₂, γ ∉ S₁ → M γ = 0)
    (g : (Fin k → 𝕜) → (Fin m → 𝕜)) (x : Fin k → 𝕜) :
    tableWeight S₁ M g x = tableWeight S₂ M g x := by
  refine prod_subset (product_subset_product_left hsub) fun p hp hnot ↦ ?_
  have hγ : p.1 ∉ S₁ := fun h1 ↦ hnot (mem_product.mpr ⟨h1, mem_univ p.2⟩)
  rw [hzero p.1 (mem_product.mp hp).1 hγ]
  simp [tableFactor]

private lemma hasFDerivAt_tableFactor {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {k : ℕ} {h : (Fin k → 𝕜) → 𝕜} {x : Fin k → 𝕜}
    (i : Fin k) (γ : MultiIndex k) (r : ℕ) (hh : ContDiffAt 𝕜 (γ.degree + 1 : ℕ) h x) :
    HasFDerivAt (tableFactor h γ r) (fderiv 𝕜 (tableFactor h γ r) x) x ∧
      fderiv 𝕜 (tableFactor h γ r) x (Pi.single i 1) =
        if 1 ≤ r then
          ((γ i + 1 : ℕ) : 𝕜) * tableFactor h γ (r - 1) x *
            (partialDerivVec 𝕜 (Pi.single i 1 + γ) h x /
              ((factorial (Pi.single i 1 + γ) : ℕ) : 𝕜))
        else 0 := by
  let instRC : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hchar : CharZero 𝕜 := @RCLike.charZero_rclike 𝕜 instRC
  let u : (Fin k → 𝕜) → 𝕜 := fun y ↦ partialDerivVec 𝕜 γ h y / (γ.factorial : 𝕜)
  have hu : HasFDerivAt u (((γ.factorial : 𝕜)⁻¹) • fderiv 𝕜 (partialDerivVec 𝕜 γ h) x) x := by
    simpa only [u, div_eq_mul_inv, mul_comm] using
      (hasFDerivAt_partialDerivVec γ hh).const_mul ((γ.factorial : 𝕜)⁻¹)
  have hpow := (hu.pow r).const_mul ((r.factorial : 𝕜)⁻¹)
  have htf_eq : (fun y ↦ ((r.factorial : 𝕜)⁻¹) * u y ^ r) = tableFactor h γ r := by
    ext y; simp [tableFactor, u, div_eq_mul_inv, mul_comm]
  rw [htf_eq] at hpow
  refine ⟨hpow.differentiableAt.hasFDerivAt, ?_⟩
  rw [hpow.fderiv]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
  cases r with
  | zero => simp
  | succ r' =>
    have h1 : 1 ≤ r' + 1 := Nat.succ_pos r'
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc, Nat.add_sub_cancel,
      ← partialDerivVec_single_add i γ hh, factorial_single_one_add i γ]
    have _hr_ne : ((r' + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r')
    have hrf_ne : ((r'.factorial : ℕ) : 𝕜) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r')
    have _hγi_ne : ((γ i + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hγf_ne : (γ.factorial : 𝕜) ≠ 0 := cast_factorial_ne_zero γ
    simp only [tableFactor, u, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp

private def addTableEntry {k m : ℕ} (M : MultiIndex k → MultiIndex m)
    (δ : MultiIndex k) (c : Fin m) : MultiIndex k → MultiIndex m :=
  fun τ ↦ if τ = δ then Pi.single c 1 + M τ else M τ

private def subTableEntry {k m : ℕ} (M : MultiIndex k → MultiIndex m)
    (δ : MultiIndex k) (c : Fin m) : MultiIndex k → MultiIndex m :=
  fun τ ↦ if τ = δ then M τ - Pi.single c 1 else M τ

private lemma isFaaTable_of_sum_eq {k m : ℕ} {α : MultiIndex k} {S : Finset (MultiIndex k)}
    (hS : α.iicFinset.erase 0 ⊆ S) (h0S : (0 : MultiIndex k) ∉ S)
    {M : MultiIndex k → MultiIndex m} (hM0 : M 0 = 0)
    (hMout : ∀ τ, τ ∉ S → M τ = 0)
    (hsum : ∑ τ ∈ S, (M τ).degree • τ = α) :
    M ∈ faaTables α m := by
  have hle_of_ne : ∀ τ ∈ S, M τ ≠ 0 → τ ≤ α := fun τ hτ hne j ↦ by
    have hpos : 1 ≤ (M τ).degree := Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp hne)
    have hj : ∑ δ ∈ S, (M δ).degree * δ j = α j := by simpa using congrFun hsum j
    calc
      τ j = 1 * τ j := (one_mul _).symm
      _ ≤ (M τ).degree * τ j := Nat.mul_le_mul_right _ hpos
      _ ≤ ∑ δ ∈ S, (M δ).degree * δ j :=
        single_le_sum (f := fun δ ↦ (M δ).degree * δ j) (fun _ _ ↦ Nat.zero_le _) hτ
      _ = α j := hj
  rw [mem_faaTables_iff, isFaaTable_def]
  refine ⟨hM0, fun τ hτ ↦ ?_, (sum_subset hS fun τ hτ hnot ↦ ?_).trans hsum⟩
  · by_cases hτS : τ ∈ S
    · by_contra hne; exact hτ (hle_of_ne τ hτS hne)
    · exact hMout τ hτS
  · have hτ0 : τ ≠ 0 := fun h0 ↦ h0S (h0 ▸ hτ)
    have hnotle : ¬ τ ≤ α := fun hle ↦ hnot (mem_erase.mpr ⟨hτ0, mem_iicFinset_iff.mpr hle⟩)
    have hMτ0 : M τ = 0 := by by_contra hne; exact hnotle (hle_of_ne τ hτ hne)
    simp [hMτ0]

private lemma outer_step_bij {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k m : ℕ}
    (i : Fin k) (α' : MultiIndex k) (c : Fin m)
    (g : (Fin k → 𝕜) → (Fin m → 𝕜)) (x : Fin k → 𝕜)
    (V : MultiIndex m → F) :
    let e : MultiIndex k := Pi.single i 1
    let S : Finset (MultiIndex k) := (e + α').iicFinset.erase 0
    ∑ M' ∈ faaTables α' m,
        (tableWeight S M' g x * partialDerivVec 𝕜 e (fun y ↦ g y c) x) •
          V (Pi.single c 1 + ∑ τ ∈ S, M' τ) =
      ∑ M ∈ faaTables (e + α') m,
        ((M e c : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) := by
  intro e S
  have he0 : e ≠ 0 := fun h ↦ by simpa [e] using congrFun h i
  have heS : e ∈ S := mem_erase.mpr ⟨he0, mem_iicFinset_iff.mpr fun j ↦ Nat.le_add_right _ _⟩
  have h0S : (0 : MultiIndex k) ∉ S := notMem_erase 0 _
  have hSS' : α'.iicFinset.erase 0 ⊆ S := fun τ hτ ↦ mem_erase.mpr ⟨(mem_erase.mp hτ).1,
    mem_iicFinset_iff.mpr fun j ↦ (mem_iicFinset_iff.mp (mem_erase.mp hτ).2 j).trans
      (Nat.le_add_left _ _)⟩
  have hrhs : ∑ M ∈ faaTables (e + α') m,
      ((M e c : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) =
      ∑ M ∈ (faaTables (e + α') m).filter (fun M ↦ 1 ≤ M e c),
        ((M e c : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) := by
    symm
    refine sum_subset (filter_subset _ _) fun M hM hnot ↦ ?_
    simp only [mem_filter, hM, true_and] at hnot
    have h0 : M e c = 0 := by omega
    simp [h0]
  rw [hrhs]
  refine sum_bij (fun M' _ ↦ addTableEntry M' e c) ?_ ?_ ?_ ?_
  · intro M' hM'
    rcases mem_faaTables_iff.mp hM' with ⟨hM'0, hM'out, hsum'⟩
    have hsumS' : ∑ τ ∈ S, (M' τ).degree • τ = α' := by
      rw [← hsum']
      symm
      refine sum_subset hSS' fun τ hτ hnot ↦ ?_
      have hτ0 : τ ≠ 0 := (mem_erase.mp hτ).1
      rw [hM'out τ fun hle ↦ hnot (mem_erase.mpr ⟨hτ0, mem_iicFinset_iff.mpr hle⟩)]
      simp
    rw [mem_filter]
    refine ⟨isFaaTable_of_sum_eq (Subset.refl S) h0S (by simp [addTableEntry, he0.symm, hM'0])
      (fun τ hτ ↦ ?_) ?_, by simp [addTableEntry]⟩
    · have hτe : τ ≠ e := fun h ↦ hτ (h ▸ heS)
      simp only [addTableEntry, hτe, ↓reduceIte]
      by_cases h0 : τ = 0
      · rwa [h0]
      · exact hM'out τ fun hle ↦ hτ (hSS' (mem_erase.mpr ⟨h0, mem_iicFinset_iff.mpr hle⟩))
    · rw [← add_sum_erase S (fun τ ↦ (M' τ).degree • τ) heS] at hsumS'
      rw [← add_sum_erase S _ heS]
      have her : ∑ τ ∈ S.erase e, (addTableEntry M' e c τ).degree • τ =
          ∑ τ ∈ S.erase e, (M' τ).degree • τ :=
        sum_congr rfl fun τ hτ ↦ by simp [addTableEntry, ne_of_mem_erase hτ]
      rw [her]
      simp only [addTableEntry, ↓reduceIte, degree_add, degree_single, add_smul, one_smul,
        add_assoc, hsumS']
  · intro M₁ _ M₂ _ heq
    ext τ d
    have h := congrFun (congrFun heq τ) d
    by_cases hτ : τ = e
    · subst hτ
      simp only [addTableEntry, ↓reduceIte, Pi.add_apply] at h
      omega
    · simpa [addTableEntry, hτ] using h
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMf, hpos⟩
    rcases mem_faaTables_iff.mp hMf with ⟨hM0, hMout, hsumM⟩
    let M' := subTableEntry M e c
    have hdeg_sub : (M' e).degree + 1 = (M e).degree := by
      have hadd : Pi.single c 1 + M' e = M e := by
        ext d; by_cases hdc : d = c
        · subst hdc; simp [M', subTableEntry]; omega
        · simp [M', subTableEntry, hdc]
      have hd := congrArg degree hadd
      rwa [degree_add, degree_single, add_comm] at hd
    have hsumS' : ∑ τ ∈ S, (M' τ).degree • τ = α' := by
      have h1 : e + ∑ τ ∈ S, (M' τ).degree • τ = e + α' := by
        rw [← hsumM, ← add_sum_erase S (fun τ ↦ (M' τ).degree • τ) heS,
          ← add_sum_erase S (fun τ ↦ (M τ).degree • τ) heS]
        have her : ∑ τ ∈ S.erase e, (M' τ).degree • τ = ∑ τ ∈ S.erase e, (M τ).degree • τ :=
          sum_congr rfl fun τ hτ ↦ by simp [M', subTableEntry, ne_of_mem_erase hτ]
        rw [her, ← add_assoc]
        congr 1
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hdeg_sub]
        ring
      ext j
      have hj := congrFun h1 j
      simp only [Pi.add_apply] at hj
      omega
    refine ⟨M', isFaaTable_of_sum_eq hSS' h0S (by simp [M', subTableEntry, he0.symm, hM0])
      (fun τ hτ ↦ ?_) hsumS', ?_⟩
    · have hτe : τ ≠ e := fun h ↦ hτ (h ▸ heS)
      simp only [M', subTableEntry, hτe, ↓reduceIte]
      by_cases h0 : τ = 0
      · rwa [h0]
      · exact hMout τ fun hle ↦ hτ (mem_erase.mpr ⟨h0, mem_iicFinset_iff.mpr hle⟩)
    · ext τ d
      by_cases hτ : τ = e
      · subst hτ
        by_cases hdc : d = c
        · subst hdc; simp [addTableEntry, M', subTableEntry]; omega
        · simp [addTableEntry, M', subTableEntry, hdc]
      · simp [addTableEntry, M', subTableEntry, hτ]
  · intro M' _
    let M := addTableEntry M' e c
    have hsum_eq : ∑ τ ∈ S, M τ = Pi.single c 1 + ∑ τ ∈ S, M' τ := by
      rw [← add_sum_erase S _ heS, ← add_sum_erase S M' heS]
      have her : ∑ τ ∈ S.erase e, M τ = ∑ τ ∈ S.erase e, M' τ :=
        sum_congr rfl fun τ hτ ↦ by simp [M, addTableEntry, ne_of_mem_erase hτ]
      rw [her]
      simp [M, addTableEntry, add_assoc]
    have hw_eq : tableWeight S M' g x * partialDerivVec 𝕜 e (fun y ↦ g y c) x =
        (M e c : 𝕜) * tableWeight S M g x := by
      have hp_mem : (e, c) ∈ S ×ˢ (univ : Finset (Fin m)) := mem_product.mpr ⟨heS, mem_univ c⟩
      rw [tableWeight, tableWeight,
        ← mul_prod_erase (S ×ˢ univ) _ hp_mem,
        ← mul_prod_erase (S ×ˢ univ) (fun p ↦ tableFactor (fun y ↦ g y p.2) p.1 (M p.1 p.2) x)
          hp_mem]
      have hrest : ∏ p ∈ (S ×ˢ univ).erase (e, c),
          tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x =
          ∏ p ∈ (S ×ˢ univ).erase (e, c),
            tableFactor (fun y ↦ g y p.2) p.1 (M p.1 p.2) x := by
        refine prod_congr rfl fun p hp ↦ ?_
        have hpne : p ≠ (e, c) := ne_of_mem_erase hp
        have hval : M p.1 p.2 = M' p.1 p.2 := by
          by_cases h1 : p.1 = e
          · have h2 : p.2 ≠ c := fun h2 ↦ hpne (Prod.ext h1 h2)
            simp [M, addTableEntry, h1, h2]
          · simp [M, addTableEntry, h1]
        rw [hval]
      rw [hrest]
      have hMec : M e c = M' e c + 1 := by simp [M, addTableEntry, add_comm]
      have hef : e.factorial = 1 := by simp [e]
      have hrf_ne : ((M' e c).factorial : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have _hr1_ne : ((M' e c + 1 : ℕ) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      simp only [tableFactor, hef, hMec, Nat.factorial_succ, Nat.cast_one, div_one, pow_succ,
        Nat.cast_mul, Nat.cast_add]
      field_simp
    rw [hsum_eq, hw_eq]

private lemma shiftTableEntry_cancel {k m : ℕ} {M : MultiIndex k → MultiIndex m}
    {δ₁ δ₂ : MultiIndex k} (hne : δ₁ ≠ δ₂) (c : Fin m) (hpos : 1 ≤ M δ₁ c) :
    addTableEntry (subTableEntry (addTableEntry (subTableEntry M δ₁ c) δ₂ c) δ₂ c) δ₁ c = M := by
  ext τ d
  by_cases h1 : τ = δ₁
  · subst h1
    by_cases hdc : d = c
    · subst hdc; simp [addTableEntry, subTableEntry, hne]; omega
    · simp [addTableEntry, subTableEntry, hne, hdc]
  · by_cases h2 : τ = δ₂
    · subst h2
      by_cases hdc : d = c
      · subst hdc; simp [addTableEntry, subTableEntry, h1]
      · simp [addTableEntry, subTableEntry, h1, hdc]
    · simp [addTableEntry, subTableEntry, h1, h2]

private lemma shiftTableEntry_sum_degree_smul {k m : ℕ} {S : Finset (MultiIndex k)}
    {M : MultiIndex k → MultiIndex m} {δ₁ δ₂ : MultiIndex k} (hne : δ₁ ≠ δ₂)
    (hδ₁ : δ₁ ∈ S) (hδ₂ : δ₂ ∈ S) (c : Fin m) (hpos : 1 ≤ M δ₁ c) :
    δ₁ + ∑ τ ∈ S, (addTableEntry (subTableEntry M δ₁ c) δ₂ c τ).degree • τ =
      δ₂ + ∑ τ ∈ S, (M τ).degree • τ := by
  let M' := addTableEntry (subTableEntry M δ₁ c) δ₂ c
  have hδ₂_er : δ₂ ∈ S.erase δ₁ := mem_erase.mpr ⟨hne.symm, hδ₂⟩
  have hdeg₁ : (M' δ₁).degree + 1 = (M δ₁).degree := by
    have hadd : Pi.single c 1 + M' δ₁ = M δ₁ := by
      ext d; by_cases hdc : d = c
      · subst hdc; simp [M', addTableEntry, subTableEntry, hne]; omega
      · simp [M', addTableEntry, subTableEntry, hne, hdc]
    have hd := congrArg degree hadd
    rwa [degree_add, degree_single, add_comm] at hd
  have hdeg₂ : (M' δ₂).degree = (M δ₂).degree + 1 := by
    simp [M', addTableEntry, subTableEntry, hne.symm, degree_add, add_comm]
  rw [← add_sum_erase S (fun τ ↦ (M' τ).degree • τ) hδ₁,
    ← add_sum_erase (S.erase δ₁) (fun τ ↦ (M' τ).degree • τ) hδ₂_er,
    ← add_sum_erase S (fun τ ↦ (M τ).degree • τ) hδ₁,
    ← add_sum_erase (S.erase δ₁) (fun τ ↦ (M τ).degree • τ) hδ₂_er]
  have hrest : ∑ τ ∈ (S.erase δ₁).erase δ₂, (M' τ).degree • τ =
      ∑ τ ∈ (S.erase δ₁).erase δ₂, (M τ).degree • τ :=
    sum_congr rfl fun τ hτ ↦ by
      have h1 : τ ≠ δ₂ := ne_of_mem_erase hτ
      have h2 : τ ≠ δ₁ := ne_of_mem_erase (mem_of_mem_erase hτ)
      simp [M', addTableEntry, subTableEntry, h1, h2]
  rw [hrest, hdeg₂]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma inner_step_bij {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k m : ℕ}
    (i : Fin k) (α' : MultiIndex k) {γ : MultiIndex k} (hγ : γ ∈ α'.iicFinset.erase 0)
    (c : Fin m) (g : (Fin k → 𝕜) → (Fin m → 𝕜)) (x : Fin k → 𝕜)
    (V : MultiIndex m → F) :
    let e : MultiIndex k := Pi.single i 1
    let S : Finset (MultiIndex k) := (e + α').iicFinset.erase 0
    ∑ M' ∈ faaTables α' m,
        ((∏ p ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
            tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x) *
          if 1 ≤ M' γ c then
            ((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
              (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x /
                ((factorial (e + γ) : ℕ) : 𝕜))
          else 0) • V (∑ τ ∈ S, M' τ) =
      ∑ M ∈ faaTables (e + α') m,
        ((((γ i + 1) * M (e + γ) c : ℕ) : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) := by
  intro e S
  have hγ0 : γ ≠ 0 := (mem_erase.mp hγ).1
  have hγle : γ ≤ α' := mem_iicFinset_iff.mp (mem_erase.mp hγ).2
  have heγ0 : e + γ ≠ 0 := fun h ↦ by simpa [e] using congrFun h i
  have hγ_ne : γ ≠ e + γ := fun h ↦ by
    have hi := congrFun h i; simp only [Pi.add_apply, e, Pi.single_eq_same] at hi; omega
  have hSS' : α'.iicFinset.erase 0 ⊆ S := fun τ hτ ↦ mem_erase.mpr ⟨(mem_erase.mp hτ).1,
    mem_iicFinset_iff.mpr fun j ↦ (mem_iicFinset_iff.mp (mem_erase.mp hτ).2 j).trans
      (Nat.le_add_left _ _)⟩
  have hγS : γ ∈ S := hSS' hγ
  have heγS : e + γ ∈ S := mem_erase.mpr ⟨heγ0,
    mem_iicFinset_iff.mpr fun j ↦ Nat.add_le_add_left (hγle j) _⟩
  have h0S : (0 : MultiIndex k) ∉ S := notMem_erase 0 _
  have hlhs : ∑ M' ∈ faaTables α' m,
      ((∏ p ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
          tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x) *
        if 1 ≤ M' γ c then
          ((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
            (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x / ((factorial (e + γ) : ℕ) : 𝕜))
        else 0) • V (∑ τ ∈ S, M' τ) =
      ∑ M' ∈ (faaTables α' m).filter (fun M' ↦ 1 ≤ M' γ c),
        ((∏ p ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
            tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x) *
          (((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
            (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x / ((factorial (e + γ) : ℕ) : 𝕜)))) •
          V (∑ τ ∈ S, M' τ) := by
    have hite : ∀ M' ∈ faaTables α' m,
        ((∏ p ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
            tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x) *
          if 1 ≤ M' γ c then
            ((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
              (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x / ((factorial (e + γ) : ℕ) : 𝕜))
          else 0) • V (∑ τ ∈ S, M' τ) =
        if 1 ≤ M' γ c then
          ((∏ p ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
              tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x) *
            (((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
              (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x / ((factorial (e + γ) : ℕ) : 𝕜)))) •
            V (∑ τ ∈ S, M' τ)
        else 0 := fun _ _ ↦ by split_ifs <;> simp
    rw [sum_congr rfl hite, ← sum_filter]
  have hrhs : ∑ M ∈ faaTables (e + α') m,
      ((((γ i + 1) * M (e + γ) c : ℕ) : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) =
      ∑ M ∈ (faaTables (e + α') m).filter (fun M ↦ 1 ≤ M (e + γ) c),
        ((((γ i + 1) * M (e + γ) c : ℕ) : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) := by
    symm
    refine sum_subset (filter_subset _ _) fun M hM hnot ↦ ?_
    simp only [mem_filter, hM, true_and] at hnot
    have h0 : M (e + γ) c = 0 := by omega
    simp [h0]
  rw [hlhs, hrhs]
  refine sum_bij (fun M' _ ↦ addTableEntry (subTableEntry M' γ c) (e + γ) c) ?_ ?_ ?_ ?_
  · intro M' hM'
    rcases mem_filter.mp hM' with ⟨hM'f, hpos⟩
    rcases mem_faaTables_iff.mp hM'f with ⟨hM'0, hM'out, hsum'⟩
    let M := addTableEntry (subTableEntry M' γ c) (e + γ) c
    have hsumS' : ∑ τ ∈ S, (M' τ).degree • τ = α' := by
      rw [← hsum']; symm
      refine sum_subset hSS' fun τ hτ hnot ↦ ?_
      have hτ0 : τ ≠ 0 := (mem_erase.mp hτ).1
      rw [hM'out τ fun hle ↦ hnot (mem_erase.mpr ⟨hτ0, mem_iicFinset_iff.mpr hle⟩)]; simp
    have hsumM : ∑ τ ∈ S, (M τ).degree • τ = e + α' := by
      dsimp only [M]
      have hsh := shiftTableEntry_sum_degree_smul hγ_ne hγS heγS c hpos
      rw [hsumS'] at hsh
      ext j; have hj := congrFun hsh j; simp only [Pi.add_apply] at hj ⊢; omega
    rw [mem_filter]
    refine ⟨isFaaTable_of_sum_eq (Subset.refl S) h0S
      (by simp [addTableEntry, subTableEntry, hγ0.symm, heγ0.symm, hM'0]) (fun τ hτ ↦ ?_)
      hsumM, by simp [addTableEntry, subTableEntry, hγ_ne.symm]⟩
    have h1 : τ ≠ e + γ := fun h ↦ hτ (h ▸ heγS)
    have h2 : τ ≠ γ := fun h ↦ hτ (h ▸ hγS)
    simp only [addTableEntry, subTableEntry, h1, h2, ↓reduceIte]
    by_cases h0 : τ = 0
    · rwa [h0]
    · exact hM'out τ fun hle ↦ hτ (hSS' (mem_erase.mpr ⟨h0, mem_iicFinset_iff.mpr hle⟩))
  · intro M₁ hM₁ M₂ hM₂ heq
    have h1 := shiftTableEntry_cancel hγ_ne c (mem_filter.mp hM₁).2
    have h2 := shiftTableEntry_cancel hγ_ne c (mem_filter.mp hM₂).2
    rw [← h1, ← h2, heq]
  · intro M hM
    rcases mem_filter.mp hM with ⟨hMf, hpos⟩
    rcases mem_faaTables_iff.mp hMf with ⟨hM0, hMout, hsumM⟩
    let M' := addTableEntry (subTableEntry M (e + γ) c) γ c
    have hsumS' : ∑ τ ∈ S, (M' τ).degree • τ = α' := by
      dsimp only [M']
      have hsh := shiftTableEntry_sum_degree_smul hγ_ne.symm heγS hγS c hpos
      rw [hsumM] at hsh
      ext j; have hj := congrFun hsh j; simp only [Pi.add_apply] at hj ⊢; omega
    refine ⟨M', mem_filter.mpr ⟨isFaaTable_of_sum_eq hSS' h0S
      (by simp [M', addTableEntry, subTableEntry, hγ0.symm, heγ0.symm, hM0]) (fun τ hτ ↦ ?_)
      hsumS', by simp [M', addTableEntry, subTableEntry, hγ_ne]⟩,
      shiftTableEntry_cancel hγ_ne.symm c hpos⟩
    have h1 : τ ≠ e + γ := fun h ↦ hτ (h ▸ heγS)
    have h2 : τ ≠ γ := fun h ↦ hτ (h ▸ hγS)
    simp only [M', addTableEntry, subTableEntry, h1, h2, ↓reduceIte]
    by_cases h0 : τ = 0
    · rwa [h0]
    · exact hMout τ fun hle ↦ hτ (mem_erase.mpr ⟨h0, mem_iicFinset_iff.mpr hle⟩)
  · intro M' hM'
    have he0 : e ≠ 0 := fun h ↦ by simpa [e] using congrFun h i
    have hpos : 1 ≤ M' γ c := (mem_filter.mp hM').2
    let M := addTableEntry (subTableEntry M' γ c) (e + γ) c
    have heγ_er : e + γ ∈ S.erase γ := mem_erase.mpr ⟨hγ_ne.symm, heγS⟩
    have hsum_eq : ∑ τ ∈ S, M τ = ∑ τ ∈ S, M' τ := by
      rw [← add_sum_erase S M hγS, ← add_sum_erase (S.erase γ) M heγ_er,
        ← add_sum_erase S M' hγS, ← add_sum_erase (S.erase γ) M' heγ_er]
      have hrest : ∑ τ ∈ (S.erase γ).erase (e + γ), M τ =
          ∑ τ ∈ (S.erase γ).erase (e + γ), M' τ :=
        sum_congr rfl fun τ hτ ↦ by
          have h1 : τ ≠ e + γ := ne_of_mem_erase hτ
          have h2 : τ ≠ γ := ne_of_mem_erase (mem_of_mem_erase hτ)
          simp [M, addTableEntry, subTableEntry, h1, h2]
      rw [hrest]
      ext d
      by_cases hdc : d = c
      · subst hdc
        simp only [Pi.add_apply, M, addTableEntry, subTableEntry, hγ_ne, hγ_ne.symm, ↓reduceIte,
          Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [M, addTableEntry, subTableEntry, hγ_ne, hγ_ne.symm, hdc]
    have hpγ : (γ, c) ∈ S ×ˢ (univ : Finset (Fin m)) := mem_product.mpr ⟨hγS, mem_univ c⟩
    have hpeγ_er : (e + γ, c) ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c) :=
      mem_erase.mpr ⟨fun h ↦ hγ_ne.symm (Prod.mk.inj h).1, mem_product.mpr ⟨heγS, mem_univ c⟩⟩
    have hw_eq : (∏ p ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
          tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x) *
        (((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
          (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x / ((factorial (e + γ) : ℕ) : 𝕜))) =
        (((γ i + 1) * M (e + γ) c : ℕ) : 𝕜) * tableWeight S M g x := by
      rw [tableWeight,
        ← mul_prod_erase (S ×ˢ univ)
          (fun p ↦ tableFactor (fun y ↦ g y p.2) p.1 (M p.1 p.2) x) hpγ,
        ← mul_prod_erase ((S ×ˢ univ).erase (γ, c))
          (fun p ↦ tableFactor (fun y ↦ g y p.2) p.1 (M p.1 p.2) x) hpeγ_er,
        ← mul_prod_erase ((S ×ˢ univ).erase (γ, c))
          (fun p ↦ tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x) hpeγ_er]
      have hrest : ∏ p ∈ ((S ×ˢ univ).erase (γ, c)).erase (e + γ, c),
          tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2) x =
          ∏ p ∈ ((S ×ˢ univ).erase (γ, c)).erase (e + γ, c),
            tableFactor (fun y ↦ g y p.2) p.1 (M p.1 p.2) x := by
        refine prod_congr rfl fun p hp ↦ ?_
        have h1 : p ≠ (e + γ, c) := ne_of_mem_erase hp
        have h2 : p ≠ (γ, c) := ne_of_mem_erase (mem_of_mem_erase hp)
        have hval : M p.1 p.2 = M' p.1 p.2 := by
          by_cases hp1 : p.1 = e + γ
          · have hp2 : p.2 ≠ c := fun hp2 ↦ h1 (Prod.ext hp1 hp2)
            simp [M, addTableEntry, subTableEntry, hp1, hp2, he0]
          · by_cases hp1' : p.1 = γ
            · have hp2 : p.2 ≠ c := fun hp2 ↦ h2 (Prod.ext hp1' hp2)
              simp [M, addTableEntry, subTableEntry, hp1', hp2, he0]
            · simp [M, addTableEntry, subTableEntry, hp1, hp1']
        rw [hval]
      rw [hrest]
      have hMγ : M γ c = M' γ c - 1 := by simp [M, addTableEntry, subTableEntry, he0]
      have hMeγ : M (e + γ) c = M' (e + γ) c + 1 := by
        simp [M, addTableEntry, subTableEntry, he0, add_comm]
      have hrf_ne : ((M' (e + γ) c).factorial : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have _hr1_ne : ((M' (e + γ) c + 1 : ℕ) : 𝕜) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have hef_ne : ((factorial (e + γ) : ℕ) : 𝕜) ≠ 0 := cast_factorial_ne_zero (e + γ)
      rw [hMγ, hMeγ]
      simp only [tableFactor, Nat.factorial_succ (M' (e + γ) c), pow_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      field_simp
    rw [hsum_eq, hw_eq]

private lemma faaTables_sum_degree_le {k m : ℕ} {α' : MultiIndex k}
    {S : Finset (MultiIndex k)} (hSS' : α'.iicFinset.erase 0 ⊆ S) (h0S : (0 : MultiIndex k) ∉ S)
    {M' : MultiIndex k → MultiIndex m} (hM' : M' ∈ faaTables α' m) :
    (∑ γ ∈ S, M' γ).degree ≤ α'.degree := by
  rcases mem_faaTables_iff.mp hM' with ⟨_, hM'out, hsum'⟩
  have hβ'_eq : ∑ γ ∈ S, M' γ = ∑ γ ∈ α'.iicFinset.erase 0, M' γ :=
    (sum_subset hSS' fun γ hγ hnot ↦ hM'out γ fun hle ↦
      hnot (mem_erase.mpr ⟨fun h0 ↦ h0S (h0 ▸ hγ), mem_iicFinset_iff.mpr hle⟩)).symm
  have hα'_deg : α'.degree = ∑ γ ∈ α'.iicFinset.erase 0, (M' γ).degree * γ.degree := by
    rw [← degree_sum_nsmul, hsum']
  have hdeg_sum : (∑ γ ∈ α'.iicFinset.erase 0, M' γ).degree =
      ∑ γ ∈ α'.iicFinset.erase 0, (M' γ).degree := by
    induction (α'.iicFinset.erase 0) using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih => rw [sum_insert hat, degree_add, ih, sum_insert hat]
  rw [hβ'_eq, hdeg_sum, hα'_deg]
  exact sum_le_sum fun γ hγ ↦ Nat.le_mul_of_pos_right _
    (Nat.pos_of_ne_zero (mt degree_eq_zero_iff.mp (mem_erase.mp hγ).1))

private lemma faaTables_combine_sums {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k m : ℕ}
    (i : Fin k) (α' : MultiIndex k) (g : (Fin k → 𝕜) → (Fin m → 𝕜)) (x : Fin k → 𝕜)
    (V : MultiIndex m → F) :
    let e : MultiIndex k := Pi.single i 1
    let S' : Finset (MultiIndex k) := α'.iicFinset.erase 0
    let S : Finset (MultiIndex k) := (e + α').iicFinset.erase 0
    (∑ c : Fin m, ∑ M ∈ faaTables (e + α') m,
        ((M e c : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ)) +
      (∑ γ ∈ S', ∑ c : Fin m, ∑ M ∈ faaTables (e + α') m,
        ((((γ i + 1) * M (e + γ) c : ℕ) : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ)) =
      ∑ M ∈ faaTables (e + α') m,
        (((α' i + 1 : ℕ) : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) := by
  intro e S' S
  simp_rw [sum_comm (t := faaTables (e + α') m)]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun M hM ↦ ?_
  simp_rw [← sum_smul, ← sum_mul]
  have hc1 : (∑ c : Fin m, (M e c : 𝕜)) = ((M e).degree : 𝕜) := by simp [degree_def]
  have hc2 : ∑ γ ∈ S', ∑ c : Fin m, (((γ i + 1) * M (e + γ) c : ℕ) : 𝕜) =
      ((∑ γ ∈ S', (γ i + 1) * (M (e + γ)).degree : ℕ) : 𝕜) := by
    push_cast; refine sum_congr rfl fun γ _ ↦ ?_; simp [degree_def, mul_sum]
  rw [hc1, hc2, ← add_smul, ← add_mul, ← Nat.cast_add]
  congr 2
  congr 1
  have hmerge : (M e).degree + ∑ γ ∈ S', (γ i + 1) * (M (e + γ)).degree =
      ∑ γ ∈ α'.iicFinset, (γ i + 1) * (M (e + γ)).degree := by
    rw [← add_sum_erase α'.iicFinset (fun γ ↦ (γ i + 1) * (M (e + γ)).degree)
      (zero_mem_iicFinset α')]
    simp [S']
  rw [hmerge]
  have hbij_δ : ∑ γ ∈ α'.iicFinset, (γ i + 1) * (M (e + γ)).degree =
      ∑ δ ∈ ((e + α').iicFinset).filter (fun δ ↦ 1 ≤ δ i), δ i * (M δ).degree := by
    refine sum_bij (fun γ _ ↦ e + γ) ?_ ?_ ?_ ?_
    · intro γ hγ
      exact mem_filter.mpr ⟨mem_iicFinset_iff.mpr fun j ↦
        Nat.add_le_add_left (mem_iicFinset_iff.mp hγ j) _, by simp [e]⟩
    · intro γ₁ _ γ₂ _ heq
      ext j; have hj := congrFun heq j; simp only [Pi.add_apply] at hj; omega
    · intro δ hδ
      rcases mem_filter.mp hδ with ⟨hδle, hδ1⟩
      refine ⟨δ - e, mem_iicFinset_iff.mpr fun j ↦ ?_, ?_⟩
      · have hj := mem_iicFinset_iff.mp hδle j
        by_cases hji : j = i
        · subst hji; simp only [Pi.sub_apply, Pi.add_apply, e, Pi.single_eq_same] at hj ⊢; omega
        · simpa [e, hji] using hj
      · ext j; by_cases hji : j = i
        · subst hji; simp [e]; omega
        · simp [e, hji]
    · intro γ _; simp [e, add_comm 1 (γ i)]
  have hfull_S : ∑ δ ∈ ((e + α').iicFinset).filter (fun δ ↦ 1 ≤ δ i), δ i * (M δ).degree =
      ∑ δ ∈ S, (M δ).degree * δ i := by
    trans ∑ δ ∈ (e + α').iicFinset, δ i * (M δ).degree
    · refine sum_subset (filter_subset _ _) fun δ hδ hnot ↦ ?_
      simp only [mem_filter, hδ, true_and] at hnot
      have h0 : δ i = 0 := by omega
      simp [h0]
    · rw [← add_sum_erase (e + α').iicFinset (fun δ ↦ δ i * (M δ).degree)
        (zero_mem_iicFinset _)]
      simp only [Pi.zero_apply, zero_mul, zero_add, S]
      exact sum_congr rfl fun δ _ ↦ mul_comm _ _
  rcases mem_faaTables_iff.mp hM with ⟨_, _, hsumM⟩
  have hi_eq : ∑ δ ∈ S, (M δ).degree * δ i = (e + α') i := by simpa using congrFun hsumM i
  rw [hbij_δ, hfull_S, hi_eq]
  simp [e, add_comm]

/-- **Multivariate Faà di Bruno formula (multiplicity-table form)**: for any `α : MultiIndex k` and
smooth maps `g : (Fin k → 𝕜) → (Fin m → 𝕜)` and `f : (Fin m → 𝕜) → F` of class `C^{|α|}` at `x`
and `g x` respectively, `partialDerivVec 𝕜 α (f ∘ g) x` expands over `M ∈ faaTables α m`. -/
theorem partialDerivVec_comp_faaTables {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k m : ℕ}
    {f : (Fin m → 𝕜) → F} {g : (Fin k → 𝕜) → (Fin m → 𝕜)} {x : Fin k → 𝕜}
    (α : MultiIndex k) (hg : ContDiffAt 𝕜 α.degree g x)
    (hf : ContDiffAt 𝕜 α.degree f (g x)) :
    partialDerivVec 𝕜 α (f ∘ g) x =
      ∑ M ∈ faaTables α m,
        ((α.factorial : 𝕜) *
          ∏ γ ∈ α.iicFinset.erase 0,
            monomial (fun c ↦ partialDerivVec 𝕜 γ (fun y ↦ g y c) x) (M γ) /
              (((M γ).factorial : 𝕜) * ((γ.factorial : 𝕜) ^ (M γ).degree))) •
          partialDerivVec 𝕜 (∑ γ ∈ α.iicFinset.erase 0, M γ) f (g x) := by
  let instRC : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hchar : CharZero 𝕜 := @RCLike.charZero_rclike 𝕜 instRC
  simp_rw [← tableWeight_eq_prod_monomial]
  induction hn : α.degree generalizing α x with
  | zero =>
    have hα : α = 0 := eq_zero_of_degree_eq_zero hn
    subst hα
    rw [faaTables_zero, sum_singleton]
    simp [tableWeight]
  | succ n ih =>
    have hα_ne : α ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨i, hi⟩ : ∃ i : Fin k, 0 < α i := by
      by_contra! h
      exact hα_ne (funext fun j ↦ Nat.eq_zero_of_le_zero (h j))
    let e : MultiIndex k := Pi.single i 1
    let α' : MultiIndex k := α - e
    have hα_eq : α = e + α' := by
      ext j; by_cases hji : j = i
      · subst hji; simp [α', e]; omega
      · simp [α', e, hji]
    have hα'_deg : α'.degree = n := by
      have h := congrArg degree hα_eq
      rw [degree_add, degree_single, hn] at h; omega
    let S' := α'.iicFinset.erase 0
    let S := (e + α').iicFinset.erase 0
    have hSS' : S' ⊆ S := fun τ hτ ↦ mem_erase.mpr ⟨(mem_erase.mp hτ).1,
      mem_iicFinset_iff.mpr fun j ↦ (mem_iicFinset_iff.mp (mem_erase.mp hτ).2 j).trans
        (Nat.le_add_left _ _)⟩
    have hfg : ContDiffAt 𝕜 (α'.degree + 1 : ℕ) (f ∘ g) x := by
      rw [hα'_deg, ← hn]; exact hf.comp x hg
    rw [hα_eq, partialDerivVec_single_add i α' hfg]
    have hg_ev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 α'.degree g y := by
      filter_upwards [hg.eventually (by simp)] with y hy
      exact hy.of_le (by norm_cast; omega)
    have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt 𝕜 α'.degree f (g y) := by
      have hg_cont : ContinuousAt g x :=
        (hg.of_le (by norm_cast; omega : (0 : WithTop ℕ∞) ≤ α.degree)).continuousAt
      filter_upwards [hg_cont.eventually (hf.eventually (by simp))] with y hy
      exact hy.of_le (by norm_cast; omega)
    have hev : partialDerivVec 𝕜 α' (f ∘ g) =ᶠ[𝓝 x]
        fun y ↦ (α'.factorial : 𝕜) • ∑ M' ∈ faaTables α' m,
          tableWeight S M' g y • partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f (g y) := by
      filter_upwards [hg_ev, hf_ev] with y hyg hyf
      rw [ih α' hyg hyf hα'_deg, smul_sum]
      refine sum_congr rfl fun M' hM' ↦ ?_
      rcases mem_faaTables_iff.mp hM' with ⟨_, hM'out, _⟩
      have hzero : ∀ γ ∈ S, γ ∉ S' → M' γ = 0 := fun γ hγ hnot ↦
        hM'out γ fun hle ↦ hnot (mem_erase.mpr ⟨(mem_erase.mp hγ).1, mem_iicFinset_iff.mpr hle⟩)
      rw [tableWeight_subset hSS' hzero g y, sum_subset hSS' hzero, mul_smul]
    rw [hev.fderiv_eq]
    have hg_coord : ∀ c : Fin m, ContDiffAt 𝕜 (n + 1 : ℕ) (fun y ↦ g y c) x := fun c ↦
      (contDiffAt_apply 𝕜 (fun _ : Fin m ↦ 𝕜) c (g x)).comp x (hn ▸ hg)
    have hg_diff : DifferentiableAt 𝕜 g x :=
      (hg.of_le (by norm_cast; omega : (1 : WithTop ℕ∞) ≤ α.degree)).differentiableAt one_ne_zero
    have hfactor_hd : ∀ (M' : MultiIndex k → MultiIndex m) (_ : M' ∈ faaTables α' m)
        (p : MultiIndex k × Fin m) (_ : p ∈ S ×ˢ (univ : Finset (Fin m))),
        HasFDerivAt (tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2))
          (if p.1 ∈ S' then
              fderiv 𝕜 (tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2)) x
            else 0) x := by
      intro M' hM' p hp
      by_cases hpS' : p.1 ∈ S'
      · simp only [hpS', ↓reduceIte]
        have hp_le : p.1 ≤ α' := mem_iicFinset_iff.mp (mem_erase.mp hpS').2
        have hp_deg : p.1.degree ≤ n := hα'_deg ▸ sum_le_sum fun j _ ↦ hp_le j
        exact (hasFDerivAt_tableFactor i p.1 (M' p.1 p.2)
          ((hg_coord p.2).of_le (by norm_cast; omega))).1
      · simp only [hpS', ↓reduceIte]
        rcases mem_faaTables_iff.mp hM' with ⟨_, hM'out, _⟩
        have h0 : M' p.1 = 0 := hM'out p.1 fun hle ↦
          hpS' (mem_erase.mpr ⟨(mem_erase.mp (mem_product.mp hp).1).1, mem_iicFinset_iff.mpr hle⟩)
        rw [h0, Pi.zero_apply]
        have hconst : tableFactor (fun y ↦ g y p.2) p.1 0 = fun _ ↦ (1 : 𝕜) := by
          ext y; simp [tableFactor]
        rw [hconst]
        exact hasFDerivAt_const (𝕜 := 𝕜) (1 : 𝕜) x
    have hM'_hd : ∀ M' ∈ faaTables α' m,
        HasFDerivAt (fun y ↦ tableWeight S M' g y • partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f (g y))
          (tableWeight S M' g x •
              ((fderiv 𝕜 (partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f) (g x)).comp (fderiv 𝕜 g x)) +
            (∑ p ∈ S ×ˢ (univ : Finset (Fin m)),
              (∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase p,
                tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) •
              (if p.1 ∈ S' then fderiv 𝕜 (tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2)) x
                else 0)).smulRight (partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f (g x))) x := by
      intro M' hM'
      have hβ'_deg : (∑ γ ∈ S, M' γ).degree ≤ n :=
        hα'_deg ▸ faaTables_sum_degree_le hSS' (notMem_erase 0 _) hM'
      have hout := (hasFDerivAt_partialDerivVec (∑ γ ∈ S, M' γ)
        ((hn ▸ hf).of_le (by norm_cast; omega))).comp x hg_diff.hasFDerivAt
      exact (hasFDerivAt_finset_prod (hfactor_hd M' hM')).smul hout
    have hsum_hd : HasFDerivAt
        (fun y ↦ (α'.factorial : 𝕜) • ∑ M' ∈ faaTables α' m,
          tableWeight S M' g y • partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f (g y))
        ((α'.factorial : 𝕜) • ∑ M' ∈ faaTables α' m,
          (tableWeight S M' g x •
              ((fderiv 𝕜 (partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f) (g x)).comp (fderiv 𝕜 g x)) +
            (∑ p ∈ S ×ˢ (univ : Finset (Fin m)),
              (∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase p,
                tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) •
              (if p.1 ∈ S' then fderiv 𝕜 (tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2)) x
                else 0)).smulRight (partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f (g x)))) x :=
      (HasFDerivAt.fun_sum hM'_hd).const_smul (α'.factorial : 𝕜)
    rw [hsum_hd.fderiv, smul_apply, sum_apply]
    let V : MultiIndex m → F := fun β ↦ partialDerivVec 𝕜 β f (g x)
    have houter_eval : ∀ M' ∈ faaTables α' m,
        (tableWeight S M' g x •
          ((fderiv 𝕜 (partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f) (g x)).comp (fderiv 𝕜 g x)))
            (Pi.single i 1) =
        ∑ c : Fin m,
          (tableWeight S M' g x * partialDerivVec 𝕜 e (fun y ↦ g y c) x) •
            V (Pi.single c 1 + ∑ γ ∈ S, M' γ) := by
      intro M' hM'
      have hβ'_deg : (∑ γ ∈ S, M' γ).degree ≤ n :=
        hα'_deg ▸ faaTables_sum_degree_le hSS' (notMem_erase 0 _) hM'
      let w : Fin m → 𝕜 := fderiv 𝕜 g x (Pi.single i 1)
      have hw_eq : w = ∑ c : Fin m, w c • Pi.single c (1 : 𝕜) := by
        ext d; simp [Pi.single_apply]
      have hwc : ∀ c : Fin m, w c = partialDerivVec 𝕜 e (fun y ↦ g y c) x := fun c ↦ by
        have hproj : HasFDerivAt (fun y ↦ g y c)
            ((ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin m ↦ 𝕜) c).comp
              (fderiv 𝕜 g x)) x :=
          (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin m ↦ 𝕜) c).hasFDerivAt.comp x
            hg_diff.hasFDerivAt
        have h1 := partialDerivVec_single_add i (0 : MultiIndex k)
          ((hg_coord c).of_le (by simp))
        have h0f : partialDerivVec 𝕜 (0 : MultiIndex k) (fun y ↦ g y c) = fun y ↦ g y c :=
          funext (partialDerivVec_zero _)
        rw [add_zero, h0f, hproj.fderiv] at h1
        exact h1.symm
      rw [smul_apply, ContinuousLinearMap.comp_apply]
      change tableWeight S M' g x • (fderiv 𝕜 (partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f) (g x) w) = _
      rw [hw_eq, map_sum, smul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [ContinuousLinearMap.map_smul, smul_smul, hwc c,
        ← partialDerivVec_single_add c (∑ γ ∈ S, M' γ)
          ((hn ▸ hf).of_le (by norm_cast; omega))]
    have hinner_eval : ∀ M' ∈ faaTables α' m,
        ((∑ p ∈ S ×ˢ (univ : Finset (Fin m)),
            (∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase p,
              tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) •
            (if p.1 ∈ S' then fderiv 𝕜 (tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2)) x
              else 0)).smulRight (V (∑ γ ∈ S, M' γ))) (Pi.single i 1) =
        ∑ γ ∈ S', ∑ c : Fin m,
          ((∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
              tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) *
            if 1 ≤ M' γ c then
              ((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
                (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x /
                  ((factorial (e + γ) : ℕ) : 𝕜))
            else 0) • V (∑ τ ∈ S, M' τ) := by
      intro M' _
      rw [ContinuousLinearMap.smulRight_apply, sum_apply, sum_smul, sum_product]
      have hsub : ∑ γ ∈ S, ∑ c : Fin m,
          (((∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
              tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) •
            (if γ ∈ S' then fderiv 𝕜 (tableFactor (fun y ↦ g y c) γ (M' γ c)) x
              else 0)) (Pi.single i 1)) • V (∑ τ ∈ S, M' τ) =
          ∑ γ ∈ S', ∑ c : Fin m,
            (((∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
                tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) •
              (if γ ∈ S' then fderiv 𝕜 (tableFactor (fun y ↦ g y c) γ (M' γ c)) x
                else 0)) (Pi.single i 1)) • V (∑ τ ∈ S, M' τ) := by
        symm
        refine sum_subset hSS' fun γ _ hnot ↦ sum_eq_zero fun c _ ↦ ?_
        simp [hnot]
      rw [hsub]
      refine sum_congr rfl fun γ hγ ↦ sum_congr rfl fun c _ ↦ ?_
      have hγle : γ ≤ α' := mem_iicFinset_iff.mp (mem_erase.mp hγ).2
      have hγdeg : γ.degree ≤ n := hα'_deg ▸ sum_le_sum fun j _ ↦ hγle j
      have hfder := (hasFDerivAt_tableFactor i γ (M' γ c)
        ((hg_coord c).of_le (by norm_cast; omega))).2
      simp only [hγ, ↓reduceIte, smul_apply, smul_eq_mul, hfder]
      rfl
    have hcongr : ∑ M' ∈ faaTables α' m,
        (tableWeight S M' g x •
            ((fderiv 𝕜 (partialDerivVec 𝕜 (∑ γ ∈ S, M' γ) f) (g x)).comp (fderiv 𝕜 g x)) +
          (∑ p ∈ S ×ˢ (univ : Finset (Fin m)),
            (∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase p,
              tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) •
            (if p.1 ∈ S' then fderiv 𝕜 (tableFactor (fun y ↦ g y p.2) p.1 (M' p.1 p.2)) x
              else 0)).smulRight (V (∑ γ ∈ S, M' γ))) (Pi.single i 1) =
        (∑ c : Fin m, ∑ M' ∈ faaTables α' m,
          (tableWeight S M' g x * partialDerivVec 𝕜 e (fun y ↦ g y c) x) •
            V (Pi.single c 1 + ∑ γ ∈ S, M' γ)) +
        ∑ γ ∈ S', ∑ c : Fin m, ∑ M' ∈ faaTables α' m,
          ((∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
              tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) *
            if 1 ≤ M' γ c then
              ((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
                (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x /
                  ((factorial (e + γ) : ℕ) : 𝕜))
            else 0) • V (∑ τ ∈ S, M' τ) := by
      simp_rw [← sum_comm (s := faaTables α' m) (t := (univ : Finset (Fin m)))]
      rw [← sum_comm (s := faaTables α' m) (t := S'), ← sum_add_distrib]
      refine sum_congr rfl fun M' hM' ↦ ?_
      rw [add_apply, houter_eval M' hM', hinner_eval M' hM']
    have houter_rw : ∑ c : Fin m, ∑ M' ∈ faaTables α' m,
        (tableWeight S M' g x * partialDerivVec 𝕜 e (fun y ↦ g y c) x) •
          V (Pi.single c 1 + ∑ γ ∈ S, M' γ) =
        ∑ c : Fin m, ∑ M ∈ faaTables (e + α') m,
          ((M e c : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) :=
      sum_congr rfl fun c _ ↦ outer_step_bij i α' c g x V
    have hinner_rw : ∑ γ ∈ S', ∑ c : Fin m, ∑ M' ∈ faaTables α' m,
        ((∏ q ∈ (S ×ˢ (univ : Finset (Fin m))).erase (γ, c),
            tableFactor (fun y ↦ g y q.2) q.1 (M' q.1 q.2) x) *
          if 1 ≤ M' γ c then
            ((γ i + 1 : ℕ) : 𝕜) * tableFactor (fun y ↦ g y c) γ (M' γ c - 1) x *
              (partialDerivVec 𝕜 (e + γ) (fun y ↦ g y c) x /
                ((factorial (e + γ) : ℕ) : 𝕜))
          else 0) • V (∑ τ ∈ S, M' τ) =
        ∑ γ ∈ S', ∑ c : Fin m, ∑ M ∈ faaTables (e + α') m,
          ((((γ i + 1) * M (e + γ) c : ℕ) : 𝕜) * tableWeight S M g x) • V (∑ τ ∈ S, M τ) :=
      sum_congr rfl fun γ hγ ↦ sum_congr rfl fun c _ ↦ inner_step_bij i α' hγ c g x V
    rw [hcongr, houter_rw, hinner_rw, faaTables_combine_sums i α' g x V, smul_sum]
    refine sum_congr rfl fun M _ ↦ ?_
    dsimp only [V, S]
    rw [smul_smul, ← mul_assoc]
    congr 2
    rw [factorial_single_one_add i α']
    push_cast
    ring

private lemma cs_active_props {k m : ℕ} {α : MultiIndex k} {β : MultiIndex m}
    {η : Fin α.degree → MultiIndex m} {ζ : Fin α.degree → MultiIndex k}
    (hp : IsConstantineSavitsPartition α β η ζ) :
    (∀ j, ζ j = 0 → η j = 0) ∧
    (∀ j, ζ j ≠ 0 → ζ j ∈ α.iicFinset.erase 0 ∧ η j ≠ 0) ∧
    (∀ i₁ i₂, ζ i₁ ≠ 0 → ζ i₂ ≠ 0 → ζ i₁ = ζ i₂ → i₁ = i₂) := by
  rcases hp with ⟨s, hzero, hpos, hlt, _, hsumζ⟩
  have hact : ∀ j : Fin α.degree, ζ j ≠ 0 ↔ s ≤ j := by
    intro j
    refine ⟨fun hj ↦ le_of_not_gt fun hjs ↦ hj (hzero j hjs).2, fun hj hζ0 ↦ ?_⟩
    have := (hpos j hj).2
    rw [hζ0, degree_zero] at this
    exact lt_irrefl 0 this
  refine ⟨fun j hj0 ↦ ?_, fun j hj ↦ ?_, fun i₁ i₂ h₁ h₂ heq ↦ ?_⟩
  · by_cases hjs : j < s
    · exact (hzero j hjs).1
    · exact False.elim ((hact j).2 (le_of_not_gt hjs) hj0)
  · have hsj : s ≤ j := (hact j).1 hj
    have hηpos : 1 ≤ (η j).degree := (hpos j hsj).1
    refine ⟨mem_erase.mpr ⟨hj, mem_iicFinset_iff.mpr fun r ↦ ?_⟩,
      mt degree_eq_zero_iff.mpr (hpos j hsj).1.ne'⟩
    have hr : ∑ idx : Fin α.degree, (η idx).degree * ζ idx r = α r := by
      simpa using congrFun hsumζ r
    calc
      ζ j r = 1 * ζ j r := (one_mul _).symm
      _ ≤ (η j).degree * ζ j r := Nat.mul_le_mul_right _ hηpos
      _ ≤ ∑ idx : Fin α.degree, (η idx).degree * ζ idx r :=
        single_le_sum (f := fun idx ↦ (η idx).degree * ζ idx r) (fun _ _ ↦ Nat.zero_le _)
          (mem_univ j)
      _ = α r := hr
  · have hs₁ := (hact i₁).1 h₁
    have hs₂ := (hact i₂).1 h₂
    rcases lt_trichotomy i₁ i₂ with h | h | h
    · have hg := hlt i₁ i₂ hs₁ h
      rw [heq] at hg
      exact False.elim (PaperLib.Fin.gradedLexLt_irrefl _ hg)
    · exact h
    · have hg := hlt i₂ i₁ hs₂ h
      rw [← heq] at hg
      exact False.elim (PaperLib.Fin.gradedLexLt_irrefl _ hg)

private lemma constantineSavitsToFaaTable_sum_eq {k m : ℕ} {α : MultiIndex k}
    (q : {q // q ∈ (boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)}) :
    ∑ γ ∈ α.iicFinset.erase 0, (constantineSavitsToFaaTable q).1 γ = q.1.1 := by
  rcases mem_sigma.mp q.2 with ⟨_, hp_mem⟩
  have hp := mem_constantineSavitsPartitions_iff.mp hp_mem
  rcases cs_active_props hp with ⟨hz0, hmemS, _⟩
  rcases hp with ⟨_, _, _, _, hsumη, _⟩
  simp only [constantineSavitsToFaaTable_apply]
  trans ∑ γ ∈ insert 0 (α.iicFinset.erase 0),
      ∑ j ∈ univ.filter (fun j : Fin α.degree ↦ q.1.2.2 j = γ), q.1.2.1 j
  · symm
    rw [sum_insert (notMem_erase 0 _),
      sum_eq_zero (fun j hj ↦ hz0 j (mem_filter.mp hj).2), zero_add]
  · rw [sum_fiberwise_of_maps_to fun j _ ↦ by
      by_cases hj0 : q.1.2.2 j = 0
      · simp [hj0]
      · exact mem_insert_of_mem (hmemS j hj0).1]
    exact hsumη

private lemma constantineSavitsToFaaTable_prod_eq {R : Type*} [CommMonoid R] {k m : ℕ}
    {α : MultiIndex k}
    (q : {q // q ∈ (boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)})
    (Φ : MultiIndex k → MultiIndex m → R) (hΦ0 : ∀ γ, Φ γ 0 = 1) :
    ∏ γ ∈ α.iicFinset.erase 0, Φ γ ((constantineSavitsToFaaTable q).1 γ) =
      ∏ j : Fin α.degree, Φ (q.1.2.2 j) (q.1.2.1 j) := by
  rcases q with ⟨⟨β, η, ζ⟩, hq⟩
  have hp : IsConstantineSavitsPartition α β η ζ :=
    mem_constantineSavitsPartitions_iff.mp (mem_sigma.mp hq).2
  rcases cs_active_props hp with ⟨_, hmemS, hinj⟩
  rcases hp with ⟨s, hz, hpos, _, _, _⟩
  dsimp only
  let F := univ.filter fun j : Fin α.degree ↦ s ≤ j
  have hζ_ne : ∀ j ∈ F, ζ j ≠ 0 := fun j hj h0 ↦
    (hpos j (mem_filter.mp hj).2).2.ne' (by rw [h0, degree_zero])
  have hsingle : ∀ j ∈ F,
      (constantineSavitsToFaaTable ⟨⟨β, η, ζ⟩, hq⟩).1 (ζ j) = η j := fun j hj ↦ by
    rw [constantineSavitsToFaaTable_apply]
    dsimp only
    exact sum_eq_single j (fun a ha haj ↦ False.elim (haj (hinj a j
      (by rw [(mem_filter.mp ha).2]; exact hζ_ne j hj) (hζ_ne j hj) (mem_filter.mp ha).2)))
      (fun hnot ↦ False.elim (hnot (mem_filter.mpr ⟨mem_univ j, rfl⟩)))
  have hrhs : ∏ j : Fin α.degree, Φ (ζ j) (η j) = ∏ j ∈ F, Φ (ζ j) (η j) := by
    symm
    refine prod_subset (subset_univ F) fun j _ hjnot ↦ ?_
    have hlt : j < s := lt_of_not_ge fun hge ↦ hjnot (mem_filter.mpr ⟨mem_univ j, hge⟩)
    rw [(hz j hlt).1, hΦ0]
  have hlhs : ∏ γ ∈ α.iicFinset.erase 0,
      Φ γ ((constantineSavitsToFaaTable ⟨⟨β, η, ζ⟩, hq⟩).1 γ) =
      ∏ γ ∈ F.image ζ, Φ γ ((constantineSavitsToFaaTable ⟨⟨β, η, ζ⟩, hq⟩).1 γ) := by
    symm
    refine prod_subset (image_subset_iff.mpr fun j hj ↦ (hmemS j (hζ_ne j hj)).1)
      fun γ _ hγnot ↦ ?_
    have hM0 : (constantineSavitsToFaaTable ⟨⟨β, η, ζ⟩, hq⟩).1 γ = 0 := by
      rw [constantineSavitsToFaaTable_apply]; dsimp only
      refine sum_eq_zero fun j hj ↦ ?_
      have hζj : ζ j = γ := (mem_filter.mp hj).2
      by_cases hjs : s ≤ j
      · exact False.elim (hγnot (mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ j, hjs⟩, hζj⟩))
      · exact (hz j (lt_of_not_ge hjs)).1
    rw [hM0, hΦ0]
  rw [hlhs, hrhs, prod_image (fun a ha b hb ↦ hinj a b (hζ_ne a ha) (hζ_ne b hb))]
  exact prod_congr rfl fun j hj ↦ by rw [hsingle j hj]

/-- **Multivariate Faà di Bruno formula (Constantine--Savits block-partition form)**: for any
`α : MultiIndex k` with `0 < α.degree` and maps `g : (Fin k → 𝕜) → (Fin m → 𝕜)` and
`f : (Fin m → 𝕜) → F` of class `C^{|α|}` at `x` and `g x`, `partialDerivVec 𝕜 α (f ∘ g) x` sums
over `β ∈ boundedPosMultiIndices m α.degree` and `p ∈ constantineSavitsPartitions α β`. -/
theorem partialDerivVec_comp_constantineSavits {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {k m : ℕ}
    {f : (Fin m → 𝕜) → F} {g : (Fin k → 𝕜) → (Fin m → 𝕜)} {x : Fin k → 𝕜}
    {α : MultiIndex k} (hα : 0 < α.degree)
    (hg : ContDiffAt 𝕜 α.degree g x) (hf : ContDiffAt 𝕜 α.degree f (g x)) :
    partialDerivVec 𝕜 α (f ∘ g) x =
      ∑ β ∈ boundedPosMultiIndices m α.degree,
        ∑ p ∈ constantineSavitsPartitions α β,
          ((α.factorial : 𝕜) *
            ∏ j : Fin α.degree,
              monomial (fun c ↦ partialDerivVec 𝕜 (p.2 j) (fun y ↦ g y c) x) (p.1 j) /
                (((p.1 j).factorial : 𝕜) * (((p.2 j).factorial : 𝕜) ^ (p.1 j).degree))) •
            partialDerivVec 𝕜 β f (g x) := by
  let term : (Σ _ : MultiIndex m,
      (Fin α.degree → MultiIndex m) × (Fin α.degree → MultiIndex k)) → F :=
    fun r ↦ ((α.factorial : 𝕜) *
      ∏ j : Fin α.degree,
        monomial (fun c ↦ partialDerivVec 𝕜 (r.2.2 j) (fun y ↦ g y c) x) (r.2.1 j) /
          (((r.2.1 j).factorial : 𝕜) * (((r.2.2 j).factorial : 𝕜) ^ (r.2.1 j).degree))) •
      partialDerivVec 𝕜 r.1 f (g x)
  rw [partialDerivVec_comp_faaTables α hg hf, ← sum_coe_sort (faaTables α m),
    ← Equiv.sum_comp (faaTablesEquivConstantineSavits hα).symm]
  trans ∑ q : ((boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)),
      term q.1
  · refine Fintype.sum_congr _ _ fun q ↦ ?_
    rw [faaTablesEquivConstantineSavits_symm_apply, constantineSavitsToFaaTable_sum_eq q,
      constantineSavitsToFaaTable_prod_eq q
        (fun γ μ ↦ monomial (fun c ↦ partialDerivVec 𝕜 γ (fun y ↦ g y c) x) μ /
          (((μ.factorial : 𝕜) * ((γ.factorial : 𝕜) ^ μ.degree))))
        (fun _ ↦ by simp)]
  · exact (sum_coe_sort
      ((boundedPosMultiIndices m α.degree).sigma (constantineSavitsPartitions α)) term).trans
      (sum_sigma (boundedPosMultiIndices m α.degree) (constantineSavitsPartitions α) term)

/-- Scalar-valued specialization of `MultiIndex.partialDerivVec_comp_constantineSavits`. -/
theorem partialDerivVec_comp_constantineSavits_scalar {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] {k m : ℕ}
    {f : (Fin m → 𝕜) → 𝕜} {g : (Fin k → 𝕜) → (Fin m → 𝕜)} {x : Fin k → 𝕜}
    {α : MultiIndex k} (hα : 0 < α.degree)
    (hg : ContDiffAt 𝕜 α.degree g x) (hf : ContDiffAt 𝕜 α.degree f (g x)) :
    partialDerivVec 𝕜 α (f ∘ g) x =
      ∑ β ∈ boundedPosMultiIndices m α.degree,
        ∑ p ∈ constantineSavitsPartitions α β,
          (α.factorial : 𝕜) * partialDerivVec 𝕜 β f (g x) *
            ∏ j : Fin α.degree,
              monomial (fun c ↦ partialDerivVec 𝕜 (p.2 j) (fun y ↦ g y c) x) (p.1 j) /
                (((p.1 j).factorial : 𝕜) * (((p.2 j).factorial : 𝕜) ^ (p.1 j).degree)) := by
  rw [partialDerivVec_comp_constantineSavits hα hg hf]
  refine sum_congr rfl fun β _ ↦ sum_congr rfl fun p _ ↦ ?_
  simp only [smul_eq_mul]
  ring

end FaaDiBruno

/-! ### Touchard Polynomial Weight Identity and Rectangular Sharpness Witness -/

section TouchardAndWitness

private lemma partialDerivVec_comp_sum_coords {d : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (γ : MultiIndex d) (x : Fin d → ℝ) :
    partialDerivVec ℝ γ (fun y : Fin d → ℝ ↦ φ (∑ j : Fin d, y j)) x =
      iteratedDeriv γ.degree φ (∑ j : Fin d, x j) := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ∑ j : Fin d, ContinuousLinearMap.proj j
  have hL_apply : ∀ y : Fin d → ℝ, L y = ∑ j : Fin d, y j := fun y ↦ by simp [L]
  have hL_single : ∀ i : Fin d, L (Pi.single i 1) = 1 := fun i ↦ by simp [L, Pi.single_apply]
  simp_rw [← hL_apply]
  induction hn : γ.degree generalizing γ x with
  | zero =>
    have hγ : γ = 0 := eq_zero_of_degree_eq_zero hn
    subst hγ; simp
  | succ n ih =>
    have hγ_ne : γ ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨i, hi⟩ : ∃ i : Fin d, 0 < γ i := by
      by_contra! h
      exact hγ_ne (funext fun j ↦ Nat.eq_zero_of_le_zero (h j))
    let e : MultiIndex d := Pi.single i 1
    let γ' : MultiIndex d := γ - e
    have hγ_eq : γ = e + γ' := by
      ext j; by_cases hji : j = i
      · subst hji; simp [γ', e]; omega
      · simp [γ', e, hji]
    have hγ'_deg : γ'.degree = n := by
      have h := congrArg degree hγ_eq
      rw [degree_add, degree_single, hn] at h; omega
    have hcd : ContDiffAt ℝ (γ'.degree + 1 : ℕ) (fun y ↦ φ (L y)) x :=
      ((hφ.comp L.contDiff).contDiffAt).of_le (by norm_cast; exact le_top)
    rw [hγ_eq, partialDerivVec_single_add i γ' hcd]
    have hfun : partialDerivVec ℝ γ' (fun y ↦ φ (L y)) = fun y ↦ iteratedDeriv n φ (L y) :=
      funext fun y ↦ ih γ' y hγ'_deg
    rw [hfun]
    have hd_iter : HasDerivAt (iteratedDeriv n φ) (iteratedDeriv (n + 1) φ (L x)) (L x) := by
      rw [iteratedDeriv_succ]
      exact ((hφ.differentiable_iteratedDeriv n
        (by norm_cast; exact WithTop.coe_lt_top n)).differentiableAt).hasDerivAt
    have hcomp : HasFDerivAt (fun y ↦ iteratedDeriv n φ (L y))
        (iteratedDeriv (n + 1) φ (L x) • L) x :=
      hd_iter.comp_hasFDerivAt x L.hasFDerivAt
    rw [hcomp.fderiv, smul_apply, hL_single i, smul_eq_mul, mul_one]

private lemma iteratedDeriv_exp_sub (c : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (t - c)) = fun t ↦ Real.exp (t - c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (s - c)) (Real.exp (t - c)) t := by
      simpa using ((hasDerivAt_id t).sub_const c).exp
    exact hd.deriv

private lemma iteratedDeriv_touchard_mgf (u : ℝ) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (u * (Real.exp t - 1))) =
      fun t ↦ Combinatorics.touchardBellPoly n (u * Real.exp t) *
        Real.exp (u * (Real.exp t - 1)) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (u * (Real.exp t - 1))
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ ((u * Real.exp t) * ψ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ u * (Real.exp s - 1)) (u * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul u
    simpa [ψ, mul_comm] using h1.exp
  induction n with
  | zero =>
    ext t; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext t
    have hpow_deriv : ∀ r : ℕ,
        HasDerivAt (fun s ↦ (Nat.stirlingSecond n r : ℝ) * (u * Real.exp s) ^ r * ψ s)
          (((Nat.stirlingSecond n r : ℝ) * ((r : ℝ) * (u * Real.exp t) ^ r +
            (u * Real.exp t) ^ (r + 1))) * ψ t) t := fun r ↦ by
      have hue : HasDerivAt (fun s ↦ u * Real.exp s) (u * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul u
      have hpr : HasDerivAt (fun s ↦ (u * Real.exp s) ^ r)
          ((r : ℝ) * (u * Real.exp t) ^ r) t := by
        convert hue.pow r using 1
        rcases r with _ | r'
        · simp
        · simp [pow_succ]; ring
      have hmul := (hpr.const_mul (Nat.stirlingSecond n r : ℝ)).mul (hψ_deriv t)
      convert hmul using 1
      ring
    have hsum_fn : (fun s ↦ Combinatorics.touchardBellPoly n (u * Real.exp s) * ψ s) =
        fun s ↦ ∑ r ∈ range (n + 1),
          (Nat.stirlingSecond n r : ℝ) * (u * Real.exp s) ^ r * ψ s := by
      ext s; simp [Combinatorics.touchardBellPoly_def, sum_mul]
    rw [hsum_fn, (HasDerivAt.fun_sum fun r _ ↦ hpow_deriv r).deriv, ← sum_mul]
    congr 1
    let X : ℝ := u * Real.exp t
    change ∑ r ∈ range (n + 1),
        (Nat.stirlingSecond n r : ℝ) * ((r : ℝ) * X ^ r + X ^ (r + 1)) =
      Combinatorics.touchardBellPoly (n + 1) X
    simp_rw [mul_add, sum_add_distrib]
    have hs1 : ∑ r ∈ range (n + 1), (Nat.stirlingSecond n r : ℝ) * ((r : ℝ) * X ^ r) =
        ∑ r ∈ range (n + 1),
          (((r + 1) * Nat.stirlingSecond n (r + 1) : ℕ) : ℝ) * X ^ (r + 1) := by
      rw [sum_range_succ' (fun r ↦ (Nat.stirlingSecond n r : ℝ) * ((r : ℝ) * X ^ r))]
      simp only [CharP.cast_eq_zero, zero_mul, mul_zero, add_zero]
      rw [sum_range_succ (fun r ↦
        (((r + 1) * Nat.stirlingSecond n (r + 1) : ℕ) : ℝ) * X ^ (r + 1))]
      rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n), mul_zero, Nat.cast_zero,
        zero_mul, add_zero]
      refine sum_congr rfl fun r _ ↦ ?_
      push_cast; ring
    rw [hs1, ← sum_add_distrib, Combinatorics.touchardBellPoly_def,
      sum_range_succ' (fun k ↦ (Nat.stirlingSecond (n + 1) k : ℝ) * X ^ k),
      Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ]
    push_cast; ring

/-- **Touchard polynomial identity for Constantine--Savits factorial weights**: for any `m : ℕ`
and `α : MultiIndex k` with `0 < α.degree`, summing the Constantine--Savits factorial weights over
all `β ∈ boundedPosMultiIndices m α.degree` and `p ∈ constantineSavitsPartitions α β` yields
`Combinatorics.touchardBellPoly α.degree (m : ℝ)`. -/
theorem sum_constantineSavits_eq_touchardBellPoly {k : ℕ} (m : ℕ)
    {α : MultiIndex k} (hα : 0 < α.degree) :
    (∑ β ∈ boundedPosMultiIndices m α.degree,
      ∑ p ∈ constantineSavitsPartitions α β,
        (α.factorial : ℝ) /
          ∏ j : Fin α.degree,
            ((p.1 j).factorial : ℝ) * (((p.2 j).factorial : ℝ) ^ (p.1 j).degree)) =
      Combinatorics.touchardBellPoly α.degree (m : ℝ) := by
  let g : (Fin k → ℝ) → (Fin m → ℝ) := fun x _ ↦ Real.exp (∑ i : Fin k, x i)
  let f : (Fin m → ℝ) → ℝ := fun y ↦ Real.exp ((∑ c : Fin m, y c) - (m : ℝ))
  have hg_cd : ContDiff ℝ ∞ g :=
    contDiff_pi.mpr fun _ ↦ Real.contDiff_exp.comp
      (ContDiff.sum fun i _ ↦ contDiff_apply ℝ (fun _ : Fin k ↦ ℝ) i)
  have hf_cd : ContDiff ℝ ∞ f :=
    Real.contDiff_exp.comp ((ContDiff.sum fun c _ ↦ contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) c).sub
      contDiff_const)
  have hcomp_eq : f ∘ g = fun x : Fin k → ℝ ↦
      Real.exp ((m : ℝ) * (Real.exp (∑ i : Fin k, x i) - 1)) := by
    ext x
    simp only [Function.comp_apply, f, g, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; ring
  have hlhs : partialDerivVec ℝ α (f ∘ g) 0 =
      Combinatorics.touchardBellPoly α.degree (m : ℝ) := by
    have hφ_mgf : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp ((m : ℝ) * (Real.exp t - 1))) :=
      Real.contDiff_exp.comp (contDiff_const.mul (Real.contDiff_exp.sub contDiff_const))
    have h1 := partialDerivVec_comp_sum_coords hφ_mgf α 0
    rw [hcomp_eq]
    exact h1.trans (by rw [iteratedDeriv_touchard_mgf (m : ℝ) α.degree]; simp)
  have hg_pd : ∀ (ζ : MultiIndex k) (c : Fin m),
      partialDerivVec ℝ ζ (fun y ↦ g y c) 0 = 1 := fun ζ _ ↦ by
    have hexp_iter : iteratedDeriv ζ.degree Real.exp = Real.exp := by
      simpa using iteratedDeriv_exp_sub 0 ζ.degree
    rw [partialDerivVec_comp_sum_coords Real.contDiff_exp ζ 0, hexp_iter]
    simp
  have hf_pd : ∀ β : MultiIndex m, partialDerivVec ℝ β f (g 0) = 1 := fun β ↦ by
    have hφ : ContDiff ℝ ∞ (fun t : ℝ ↦ Real.exp (t - (m : ℝ))) :=
      Real.contDiff_exp.comp (contDiff_id.sub contDiff_const)
    have h1 := partialDerivVec_comp_sum_coords hφ β (g 0)
    rw [h1, iteratedDeriv_exp_sub (m : ℝ) β.degree]
    simp [g]
  have hrhs := partialDerivVec_comp_constantineSavits_scalar hα
    (hg_cd.contDiffAt.of_le (by norm_cast; exact le_top))
    (hf_cd.contDiffAt.of_le (by norm_cast; exact le_top)) (x := 0)
  rw [hlhs] at hrhs
  rw [hrhs]
  refine sum_congr rfl fun β _ ↦ sum_congr rfl fun p _ ↦ ?_
  simp only [hg_pd, hf_pd, monomial_def, one_pow, prod_const_one, mul_one, one_div]
  rw [prod_inv_distrib, ← div_eq_mul_inv]

/-- Rational version of `MultiIndex.sum_constantineSavits_eq_touchardBellPoly`. -/
theorem sum_constantineSavits_eq_touchardBellPoly_rat {k : ℕ} (m : ℕ)
    {α : MultiIndex k} (hα : 0 < α.degree) :
    (∑ β ∈ boundedPosMultiIndices m α.degree,
      ∑ p ∈ constantineSavitsPartitions α β,
        (α.factorial : ℚ) /
          ∏ j : Fin α.degree,
            ((p.1 j).factorial : ℚ) * (((p.2 j).factorial : ℚ) ^ (p.1 j).degree)) =
      Combinatorics.touchardBellPoly α.degree (m : ℚ) := by
  apply Rat.cast_injective (α := ℝ)
  have hmap := Combinatorics.map_touchardBellPoly (Rat.castHom ℝ) α.degree (m : ℚ)
  simp only [eq_ratCast, Rat.cast_natCast] at hmap
  push_cast
  rw [hmap]
  exact sum_constantineSavits_eq_touchardBellPoly m hα

/-- Commutative `ℚ`-algebra version of `MultiIndex.sum_constantineSavits_eq_touchardBellPoly`. -/
theorem sum_constantineSavits_eq_touchardBellPoly_algebra {R : Type*} [CommRing R] [Algebra ℚ R]
    {k : ℕ} (m : ℕ) {α : MultiIndex k} (hα : 0 < α.degree) :
    (∑ β ∈ boundedPosMultiIndices m α.degree,
      ∑ p ∈ constantineSavitsPartitions α β,
        algebraMap ℚ R
          ((α.factorial : ℚ) /
            ∏ j : Fin α.degree,
              ((p.1 j).factorial : ℚ) * (((p.2 j).factorial : ℚ) ^ (p.1 j).degree))) =
      Combinatorics.touchardBellPoly α.degree (m : R) := by
  have hmap := Combinatorics.map_touchardBellPoly (algebraMap ℚ R) α.degree (m : ℚ)
  rw [map_natCast] at hmap
  rw [← hmap, ← sum_constantineSavits_eq_touchardBellPoly_rat m hα]
  simp [map_sum]

/-- Rectangular (`k = 2`, `m = 1`) degree-`2` sharpness and non-vacuity witness for
`α = ![1, 1] : MultiIndex 2`: `α` has `2` active blocks at `β = ![2]` (`s = 0 : Fin 2`, with
`2 = α.degree > 1 = m` active blocks) and `1` active block with `s = 1 : Fin 2` (`1`-indexed
threshold `j = 2 > 1 = m`) at `β = ![1]`, showing that the `1`-indexed threshold `j` ranges over
`1 ≤ j ≤ α.degree`, i.e. `s : Fin α.degree`, rather than `j ≤ m`, together with the Touchard sum
`2`. -/
theorem exists_rectangular_constantineSavits_witness :
    let α : MultiIndex 2 := ![1, 1]
    (constantineSavitsPartitions α (![1] : MultiIndex 1)).Nonempty ∧
    (∃ p ∈ constantineSavitsPartitions α (![2] : MultiIndex 1),
      p.1 ⟨0, by simp [α, degree_def]⟩ ≠ 0 ∧ p.2 ⟨0, by simp [α, degree_def]⟩ ≠ 0) ∧
    Combinatorics.touchardBellPoly α.degree (1 : ℝ) = 2 := by
  intro α
  have hdeg : degree α = 2 := by simp [α, degree_def, Fin.sum_univ_two]
  let e2 : Fin (degree α) ≃ Fin 2 := finCongr hdeg
  refine ⟨?_, ?_, ?_⟩
  · let η₁ : Fin (degree α) → MultiIndex 1 := fun i ↦ if e2 i = 0 then 0 else ![1]
    let ζ₁ : Fin (degree α) → MultiIndex 2 := fun i ↦ if e2 i = 0 then 0 else ![1, 1]
    refine ⟨(η₁, ζ₁), mem_constantineSavitsPartitions_iff.mpr
      ⟨e2.symm 1, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i₁ i₂ hs₁ hlt ↦ ?_, ?_, ?_⟩⟩
    · have hi0 : i.1 = 0 := by
        have _hlt1 : i.1 < (e2.symm 1).1 := Fin.lt_def.mp hi
        have hs1 : (e2.symm 1).1 = 1 := by simp [e2]
        omega
      have he : e2 i = 0 := Fin.ext (by simpa [e2] using hi0)
      simp [η₁, ζ₁, he]
    · have _hi2 : i.1 < 2 := i.2.trans_eq hdeg
      have hs1 : (e2.symm 1).1 = 1 := by simp [e2]
      have hi1 : i.1 = 1 := by have := Fin.le_def.mp hi; omega
      have he : e2 i = 1 := Fin.ext (by simpa [e2] using hi1)
      dsimp only [η₁, ζ₁]
      rw [he]
      simp [degree_def, Fin.sum_univ_two]
    · exfalso
      have _hi₂ : i₂.1 < 2 := i₂.2.trans_eq hdeg
      have hs1 : (e2.symm 1).1 = 1 := by simp [e2]
      have := Fin.le_def.mp hs₁; have := Fin.lt_def.mp hlt; omega
    · ext c; fin_cases c
      rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
      simp [η₁]
    · ext r
      rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
      dsimp only [η₁, ζ₁]
      rw [e2.apply_symm_apply, e2.apply_symm_apply]
      fin_cases r <;> simp [α, degree_def]
  · let η₂ : Fin (degree α) → MultiIndex 1 := fun _ ↦ ![1]
    let ζ₂ : Fin (degree α) → MultiIndex 2 := fun i ↦ if e2 i = 0 then ![0, 1] else ![1, 0]
    refine ⟨(η₂, ζ₂), mem_constantineSavitsPartitions_iff.mpr
      ⟨e2.symm 0, fun i hi ↦ ?_, fun i _ ↦ ?_, fun i₁ i₂ _ hlt ↦ ?_, ?_, ?_⟩, ?_, ?_⟩
    · exfalso
      have hs0 : (e2.symm 0).1 = 0 := by simp [e2]
      have := Fin.lt_def.mp hi; omega
    · dsimp only [η₂, ζ₂]
      split_ifs <;> simp [degree_def, Fin.sum_univ_two]
    · have _hi₂_lt : i₂.1 < 2 := i₂.2.trans_eq hdeg
      have hi₁ : e2 i₁ = 0 := Fin.ext (by have := Fin.lt_def.mp hlt; dsimp [e2]; omega)
      have hi₂ : e2 i₂ = 1 := Fin.ext (by have := Fin.lt_def.mp hlt; dsimp [e2]; omega)
      dsimp only [ζ₂]
      rw [hi₁, hi₂]
      simp only [↓reduceIte, one_ne_zero]
      rw [PaperLib.Fin.gradedLexLt_def]
      right
      refine ⟨by simp [PaperLib.Fin.multiDegree_def, Fin.sum_univ_two],
        ⟨0, fun j hj ↦ False.elim (Nat.not_lt_zero _ (Fin.lt_def.mp hj)), by simp⟩⟩
    · ext c; fin_cases c
      rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
      simp [η₂]
    · ext r
      rw [Finset.sum_apply, ← Equiv.sum_comp e2.symm, Fin.sum_univ_two]
      dsimp only [η₂, ζ₂]
      rw [e2.apply_symm_apply, e2.apply_symm_apply]
      fin_cases r <;> simp [α, degree_def]
    · intro h0; simpa [η₂] using congrFun h0 0
    · intro h0
      have he0 : e2 ⟨0, by simp [α, degree_def]⟩ = 0 := rfl
      have h1 := congrFun h0 1
      dsimp only [ζ₂] at h1
      rw [he0] at h1
      simp at h1
  · rw [hdeg, Combinatorics.touchardBellPoly_def, sum_range_succ, sum_range_succ, sum_range_one]
    simp [Nat.stirlingSecond_succ_zero, Nat.stirlingSecond_one_right, Nat.stirlingSecond_self]
    norm_num

end TouchardAndWitness

end MultiIndex
