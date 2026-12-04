module

public import PaperLib.Algebra.OreExtension.QuasiCommutativePBW
public import PaperLib.RingTheory.FilteredAlgebra.GelfandKirillov
public import Mathlib.RingTheory.FiniteType

/-!
# Finite Type and Gelfand–Kirillov Dimension of Skew PBW Extensions

This module proves that skew PBW extensions preserve finite generation as a `k`-algebra
(`finiteType_of_isSkewPBWExtension`) and determines the exact Gelfand–Kirillov dimension
`GKdim_k(A) = r + n` for skew PBW extensions over `k[t_1, …, t_r]` (`gkDim_eq_of_mvPolynomial`)
and `k[t]` (`gkDim_eq_of_polynomial`) under affine twist degrees and scalar `d_{i,j}`,
illustrated by the first Weyl algebra (`weylAlgebra_gkDim`).

## Main declarations

- `SkewPBW.IsSkewPBWExtension.finiteType_of_isSkewPBWExtension`
- `SkewPBW.IsSkewPBWExtension.finiteType_of_mvPolynomial`
- `SkewPBW.IsSkewPBWExtension.finiteType_of_polynomial`
- `SkewPBW.IsSkewPBWExtension.gkDim_eq_of_mvPolynomial`
- `SkewPBW.IsSkewPBWExtension.gkDim_eq_of_polynomial`
- `SkewPBW.weylAlgebra_gkDim`
-/

public section

namespace SkewPBW

namespace IsSkewPBWExtension

private lemma finsupp_split_min {A : Type*} [Monoid A] {n : ℕ} (x : Fin n → A)
    {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    let i₀ := α.support.min' (Finsupp.support_nonempty_iff.mpr hα)
    let α' := α - Finsupp.single i₀ 1
    α i₀ ≠ 0 ∧ Finsupp.single i₀ 1 + α' = α ∧ α'.degree + 1 = α.degree ∧
      (∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m) ∧ monomial x α = x i₀ * monomial x α' := by
  have hne := Finsupp.support_nonempty_iff.mpr hα
  let i₀ := α.support.min' hne; let α' := α - Finsupp.single i₀ 1
  have hi₀ : α i₀ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have hα_eq : Finsupp.single i₀ 1 + α' = α := by
    ext m; by_cases hm : m = i₀ <;> simp [α', hm]; omega
  have hdeg : α'.degree + 1 = α.degree := by
    have hs : (Finsupp.single i₀ 1).degree + α'.degree = α.degree := by rw [← map_add, hα_eq]
    simp only [Finsupp.degree_single] at hs; omega
  have hle : ∀ m : Fin n, α' m ≠ 0 → i₀ ≤ m := fun m hm ↦ by_contra fun hlt ↦
    hlt (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [α', h0] at hm))
  exact ⟨hi₀, hα_eq, hdeg, hle,
    by conv_lhs => rw [← hα_eq]; exact (mul_monomial_of_le x hle).symm⟩


private lemma finsupp_finset_sum_apply {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]

private lemma finsupp_exists_mem_support_of_sum {α β κ : Type*} [AddCommMonoid β]
    {s : Finset κ} {f : κ → α →₀ β} {a : α} (ha : a ∈ (∑ k ∈ s, f k).support) :
    ∃ k ∈ s, a ∈ (f k).support := by
  have hne : ∑ k ∈ s, f k a ≠ 0 := by
    rw [← finsupp_finset_sum_apply]; exact Finsupp.mem_support_iff.mp ha
  obtain ⟨k, hk, hka⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, hk, Finsupp.mem_support_iff.mpr hka⟩

/-! ### 4. Finite type and Gelfand–Kirillov dimension over polynomial rings -/

section GelfandKirillov

open scoped Polynomial

theorem finiteType_of_isSkewPBWExtension {k R A : Type*} [CommSemiring k] [Ring R]
    [Algebra k R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A} {n : ℕ} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) [Algebra.FiniteType k R] :
    Algebra.FiniteType k A := by
  obtain ⟨t, ht, htop⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := k) (A := R))
  refine ⟨Subalgebra.fg_def.mpr ⟨ι '' t ∪ Set.range x,
    (ht.image ι).union (Set.finite_range x), eq_top_iff.mpr fun a _ ↦ ?_⟩⟩
  rw [h.coords_spec a, Finsupp.sum]
  refine Subalgebra.sum_mem _ fun α _ ↦ Subalgebra.mul_mem _ ?_ ?_
  · have hm : ι (h.coords a α) ∈ Subalgebra.map ι (Algebra.adjoin k t) :=
      Subalgebra.mem_map.mpr ⟨h.coords a α, htop ▸ trivial, rfl⟩
    rw [AlgHom.map_adjoin] at hm; exact Algebra.adjoin_mono Set.subset_union_left hm
  · rw [monomial_def]; refine Subalgebra.list_prod_mem _ fun y hy ↦ ?_
    rcases List.mem_ofFn.mp hy with ⟨i, rfl⟩
    exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) _

theorem finiteType_of_mvPolynomial {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {r n : ℕ} {ι : MvPolynomial (Fin r) k →ₐ[k] A} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) : Algebra.FiniteType k A :=
  h.finiteType_of_isSkewPBWExtension

theorem finiteType_of_polynomial {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {n : ℕ} {ι : Polynomial k →ₐ[k] A} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x) : Algebra.FiniteType k A :=
  h.finiteType_of_isSkewPBWExtension

private lemma mvPoly_totalDegree_sum_le {k σ κ : Type*} [CommSemiring k] (s : Finset κ)
    (f : κ → MvPolynomial σ k) (D : ℕ) (hf : ∀ a ∈ s, (f a).totalDegree ≤ D) :
    (∑ a ∈ s, f a).totalDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)))

section MvPolyGK

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] {r n : ℕ}
  {ι : MvPolynomial (Fin r) k →ₐ[k] A} {x : Fin n → A}

private lemma mvPoly_sum_eq_zero {r : ℕ} {s : Fin r →₀ ℕ} (hs : (s.sum fun _ e ↦ e) = 0) :
    s = 0 := by
  classical
  exact Finsupp.ext fun j ↦ by_contra fun hj ↦ by
    have h1 := Finset.single_le_sum (f := fun m ↦ s m) (fun _ _ ↦ Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hj)
    have h2 : 1 ≤ s j := Nat.pos_of_ne_zero hj; rw [Finsupp.sum] at hs; omega

private lemma mvPoly_monomial_split {r : ℕ} {s : Fin r →₀ ℕ} (hs : s ≠ 0) :
    ∃ (j : Fin r) (s' : Fin r →₀ ℕ), (s'.sum fun _ e ↦ e) + 1 = (s.sum fun _ e ↦ e) ∧
      MvPolynomial.monomial s (1 : k) = MvPolynomial.X j * MvPolynomial.monomial s' 1 := by
  have hne := Finsupp.support_nonempty_iff.mpr hs
  let j := s.support.min' hne; let s' := s - Finsupp.single j 1
  have hj : s j ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hne)
  have heq : Finsupp.single j 1 + s' = s := by
    ext m; by_cases hm : m = j <;> simp [s', hm]; omega
  have hdeg : (s'.sum fun _ e ↦ e) + 1 = s.sum fun _ e ↦ e := by
    have hd := congrArg (fun f : Fin r →₀ ℕ ↦ f.sum fun _ e ↦ e) heq
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      at hd
    omega
  refine ⟨j, s', hdeg, ?_⟩
  rw [← heq, ← one_mul (1 : k), ← MvPolynomial.monomial_mul_monomial,
    ← MvPolynomial.X_pow_eq_monomial, pow_one, one_mul]

private lemma mvPoly_sigma_totalDegree_le (h : IsSkewPBWExtension ι.toRingHom n x)
    (hσ : ∀ (i : Fin n) (j : Fin r), (h.sigmaAlgHom i (MvPolynomial.X j)).totalDegree ≤ 1)
    (i : Fin n) (p : MvPolynomial (Fin r) k) :
    (h.sigmaAlgHom i p).totalDegree ≤ p.totalDegree := by
  classical
  have hmon : ∀ (d : ℕ) (s : Fin r →₀ ℕ), (s.sum fun _ e ↦ e) = d →
      (h.sigmaAlgHom i (MvPolynomial.monomial s 1)).totalDegree ≤ d := by
    intro d; induction d with
    | zero => intro s hsd; rw [mvPoly_sum_eq_zero hsd]; simp
    | succ d ih =>
      intro s hsd; obtain ⟨j, s', hdeg, hmul⟩ := mvPoly_monomial_split (k := k) (s := s)
        (fun h0 ↦ by subst h0; simp at hsd)
      rw [hmul, map_mul]
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by have := hσ i j; have := ih s' (by omega); omega)
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine mvPoly_totalDegree_sum_le p.support _ p.totalDegree fun s hs ↦ ?_
  rw [show MvPolynomial.monomial s (p.coeff s) = p.coeff s • MvPolynomial.monomial s 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((hmon _ s rfl).trans (MvPolynomial.le_totalDegree hs))

private lemma mvPoly_delta_totalDegree_le (h : IsSkewPBWExtension ι.toRingHom n x)
    (hσ : ∀ (i : Fin n) (j : Fin r), (h.sigmaAlgHom i (MvPolynomial.X j)).totalDegree ≤ 1)
    (i : Fin n) (Dδ : ℕ)
    (hDδ : ∀ j : Fin r, (h.sigmaDerivation i (MvPolynomial.X j)).totalDegree ≤ Dδ)
    (p : MvPolynomial (Fin r) k) : (h.sigmaDerivation i p).totalDegree ≤ p.totalDegree + Dδ := by
  classical
  have hmon : ∀ (d : ℕ) (s : Fin r →₀ ℕ), (s.sum fun _ e ↦ e) = d →
      (h.sigmaDerivation i (MvPolynomial.monomial s 1)).totalDegree ≤ d + Dδ := by
    intro d; induction d with
    | zero =>
      intro s hsd; rw [mvPoly_sum_eq_zero hsd, MvPolynomial.monomial_zero', map_one,
        (h.sigmaDerivation i).map_one, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    | succ d ih =>
      intro s hsd; obtain ⟨j, s', hdeg, hmul⟩ := mvPoly_monomial_split (k := k) (s := s)
        (fun h0 ↦ by subst h0; simp at hsd)
      rw [hmul, (h.sigmaDerivation i).leibniz]
      have hs1 := hσ i j
      have hs2 := (MvPolynomial.totalDegree_monomial_le (R := k) s' 1).trans (by omega :
        (s'.sum fun _ e ↦ e) ≤ d)
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le
        ((MvPolynomial.totalDegree_mul _ _).trans (by have := ih s' (by omega); omega))
        ((MvPolynomial.totalDegree_mul _ _).trans (by have := hDδ j; omega)))
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine mvPoly_totalDegree_sum_le p.support _ (p.totalDegree + Dδ) fun s hs ↦ ?_
  rw [show MvPolynomial.monomial s (p.coeff s) = p.coeff s • MvPolynomial.monomial s 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans
    ((hmon _ s rfl).trans (add_le_add (MvPolynomial.le_totalDegree hs) le_rfl))

private noncomputable def skewWeightSubmodule (h : IsSkewPBWExtension ι.toRingHom n x)
    (W m : ℕ) : Submodule k A where
  carrier := {a : A | ∀ α ∈ (h.coords a).support, (h.coords a α).totalDegree + W * α.degree ≤ m}
  zero_mem' := by simp
  add_mem' {a b} ha hb α hα := by
    classical
    rw [h.coords_add] at hα
    have h1 (c d : A) (hc : α ∈ (h.coords c).support →
        (h.coords c α).totalDegree + W * α.degree ≤ m)
        (hd : (h.coords d α).totalDegree + W * α.degree ≤ m) :
        (h.coords c α + h.coords d α).totalDegree + W * α.degree ≤ m := by
      by_cases hcm : α ∈ (h.coords c).support
      · have := MvPolynomial.totalDegree_add (h.coords c α) (h.coords d α); have := hc hcm; omega
      · rw [Finsupp.notMem_support_iff.mp hcm, zero_add]; exact hd
    rcases Finset.mem_union.mp (Finsupp.support_add hα) with ha' | hb'
    · rw [h.coords_add, Finsupp.add_apply, add_comm (h.coords a α)]; exact h1 b a (hb α) (ha α ha')
    · rw [h.coords_add, Finsupp.add_apply]; exact h1 a b (ha α) (hb α hb')
  smul_mem' t {a} ha α hα := by
    have ht : t • a = ι.toRingHom (algebraMap k (MvPolynomial (Fin r) k) t) * a := by
      rw [Algebra.smul_def, ← ι.commutes t]; rfl
    rw [ht, h.coords_ι_mul] at hα ⊢
    have hα' := Finsupp.support_smul hα; rw [Finsupp.coe_smul, Pi.smul_apply]
    have hsm : (algebraMap k (MvPolynomial (Fin r) k) t • h.coords a α).totalDegree ≤
        (h.coords a α).totalDegree := by
      rw [smul_eq_mul, MvPolynomial.algebraMap_eq]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    have := ha α hα'; omega

private lemma mem_skewWeightSubmodule_ι_mul (h : IsSkewPBWExtension ι.toRingHom n x)
    (W m₁ m₂ : ℕ) {p : MvPolynomial (Fin r) k} (hp : p.totalDegree ≤ m₁)
    {a : A} (ha : a ∈ skewWeightSubmodule h W m₂) :
    ι.toRingHom p * a ∈ skewWeightSubmodule h W (m₁ + m₂) := fun α hα ↦ by
  rw [h.coords_ι_mul] at hα ⊢
  have hα' := Finsupp.support_smul hα; rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have := MvPolynomial.totalDegree_mul p (h.coords a α); have := ha α hα'; omega

private lemma skewWeight_monomial_mem (h : IsSkewPBWExtension ι.toRingHom n x) (W : ℕ)
    (α : Fin n →₀ ℕ) : monomial x α ∈ skewWeightSubmodule h W (W * α.degree) := fun γ hγ ↦ by
  rw [h.coords_monomial] at hγ ⊢
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
  simp [MvPolynomial.totalDegree_one]

private lemma skewWeight_var_mul_monomial (h : IsSkewPBWExtension ι.toRingHom n x)
    (hσ : ∀ (i : Fin n) (j : Fin r), (h.sigmaAlgHom i (MvPolynomial.X j)).totalDegree ≤ 1)
    (hd : ∀ i j : Fin n, h.mulVarCoeff i j ∈ Set.range (algebraMap k (MvPolynomial (Fin r) k)))
    (W : ℕ)
    (hWδ : ∀ i : Fin n, ∀ j : Fin r, (h.sigmaDerivation i (MvPolynomial.X j)).totalDegree ≤ W)
    (hWr0 : ∀ i j : Fin n, (h.mulVarR0 i j).totalDegree ≤ W)
    (hWrk : ∀ i j l : Fin n, (h.mulVarRk i j l).totalDegree ≤ W) :
    ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree ≤ d → ∀ i : Fin n,
      ∃ (c : MvPolynomial (Fin r) k) (rem : A),
        c ∈ Set.range (algebraMap k (MvPolynomial (Fin r) k)) ∧
        x i * monomial x α = ι.toRingHom c * monomial x (α + Finsupp.single i 1) + rem ∧
        rem ∈ skewWeightSubmodule h W (W * (α.degree + 1)) ∧
        ∀ β ∈ (h.coords rem).support, β.degree ≤ α.degree := by
  classical
  have hmono : ∀ {m₁ m₂}, m₁ ≤ m₂ → skewWeightSubmodule h W m₁ ≤ skewWeightSubmodule h W m₂ :=
    fun hmn _ ha α hα ↦ (ha α hα).trans hmn
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro α hαd i; let S := Finset.univ.filter (fun m : Fin n ↦ m < i ∧ α m ≠ 0)
    by_cases hS : S.Nonempty
    · have hne : α.support.Nonempty :=
        let ⟨m, hm⟩ := hS; ⟨m, Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hm).2.2⟩
      obtain ⟨_, hα_eq, hdeg_α', hi₀_le, hmon_eq⟩ :=
        finsupp_split_min x (Finsupp.support_nonempty_iff.mp hne)
      set i₀ := α.support.min' hne; set α' := α - Finsupp.single i₀ 1
      have hi₀_lt : i₀ < i := let ⟨m, hm⟩ := hS
        (Finset.min'_le _ m (Finsupp.mem_support_iff.mpr (Finset.mem_filter.mp hm).2.2)).trans_lt
          (Finset.mem_filter.mp hm).2.1
      have hih (l : Fin n) (β : Fin n →₀ ℕ) (hβ : β.degree ≤ α'.degree) :
          x l * monomial x β ∈ skewWeightSubmodule h W (W * (β.degree + 1)) ∧
          ∀ γ ∈ (h.coords (x l * monomial x β)).support, γ.degree ≤ β.degree + 1 := by
        obtain ⟨cβ, remβ, ⟨tβ, htβ⟩, hcβe, hremβw, hremβd⟩ := ih β.degree (by omega) β le_rfl l
        rw [hcβe]
        refine ⟨(skewWeightSubmodule h W _).add_mem (fun γ hγ ↦ ?_) hremβw, fun γ hγ ↦ ?_⟩
        · rw [h.coords_ι_mul_monomial] at hγ ⊢
          obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
          rw [Finsupp.single_eq_same, ← htβ, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C,
            zero_add, map_add, Finsupp.degree_single]
        · rw [h.coords_add] at hγ; rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
          · rw [h.coords_ι_mul_monomial] at h1
            obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h1); simp
          · exact (hremβd γ h2).trans (Nat.le_succ _)
      obtain ⟨c₁, rem₁, ⟨t₁, ht₁⟩, hc₁e, hrem₁w, hrem₁d⟩ := ih α'.degree (by omega) α' le_rfl i
      obtain ⟨td, htd⟩ := hd i₀ i
      have hd_deg : (h.mulVarCoeff i₀ i).totalDegree = 0 := by
        rw [← htd, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C]
      have hrem₁l : x i₀ * rem₁ ∈ skewWeightSubmodule h W (W * (α.degree + 1)) ∧
          ∀ γ ∈ (h.coords (x i₀ * rem₁)).support, γ.degree ≤ α.degree := by
        have hs (q : MvPolynomial (Fin r) k) (β : Fin n →₀ ℕ) (hβd : β.degree ≤ α'.degree)
            (hβw : q.totalDegree + W * β.degree ≤ W * (α'.degree + 1)) :
            x i₀ * (ι.toRingHom q * monomial x β) ∈ skewWeightSubmodule h W (W * (α.degree + 1)) ∧
            ∀ γ ∈ (h.coords (x i₀ * (ι.toRingHom q * monomial x β))).support,
              γ.degree ≤ α.degree := by
          have hsp : x i₀ * (ι.toRingHom q * monomial x β) =
              ι.toRingHom (h.sigmaAlgHom i₀ q) * (x i₀ * monomial x β) +
                ι.toRingHom (h.sigmaDerivation i₀ q) * monomial x β := by
            rw [← mul_assoc, h.mul_ι_eq i₀ q, add_mul, mul_assoc, h.sigmaAlgHom_apply,
              h.sigmaDerivation_apply]
          have ha1 : W * (α.degree + 1) = W * (α'.degree + 1) + W := by
            rw [← hdeg_α', mul_add W (α'.degree + 1) 1, mul_one]
          have hb1 : W * (β.degree + 1) = W * β.degree + W := by rw [mul_add, mul_one]
          refine ⟨hsp ▸ (skewWeightSubmodule h W _).add_mem
            (hmono (by omega) (mem_skewWeightSubmodule_ι_mul h W q.totalDegree (W * (β.degree + 1))
              (mvPoly_sigma_totalDegree_le h hσ i₀ q) (hih i₀ β hβd).1))
            (hmono (by omega) (mem_skewWeightSubmodule_ι_mul h W (q.totalDegree + W) (W * β.degree)
              (mvPoly_delta_totalDegree_le h hσ i₀ W (hWδ i₀) q)
              (skewWeight_monomial_mem h W β))), fun γ hγ ↦ ?_⟩
          rw [hsp, h.coords_add] at hγ
          rcases Finset.mem_union.mp (Finsupp.support_add hγ) with h1 | h2
          · rw [h.coords_ι_mul] at h1
            exact ((hih i₀ β hβd).2 γ (Finsupp.support_smul h1)).trans (by omega)
          · rw [h.coords_ι_mul_monomial] at h2
            obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset h2); omega
        have hsum : x i₀ * rem₁ = (h.coords rem₁).sum fun β q ↦
            x i₀ * (ι.toRingHom q * monomial x β) := by
          conv_lhs => rw [h.coords_spec rem₁, Finsupp.mul_sum]
        rw [hsum, Finsupp.sum]
        refine ⟨Submodule.sum_mem _ fun β hβ ↦
            (hs _ β (hrem₁d β hβ) (hrem₁w β hβ)).1, fun γ hγ ↦ ?_⟩
        rw [h.coords_finset_sum] at hγ; obtain ⟨β, hβ, hγβ⟩ := finsupp_exists_mem_support_of_sum hγ
        exact (hs _ β (hrem₁d β hβ) (hrem₁w β hβ)).2 γ hγβ
      let rem := ι.toRingHom (h.mulVarCoeff i₀ i) * (x i₀ * rem₁) +
        (ι.toRingHom (h.mulVarR0 i₀ i) * monomial x α' +
          ∑ l : Fin n, ι.toRingHom (h.mulVarRk i₀ i l) * (x l * monomial x α'))
      have hc₁s : h.sigma i₀ c₁ = c₁ := by
        rw [← ht₁, ← h.sigmaAlgHom_apply]; exact (h.sigmaAlgHom i₀).commutes t₁
      have hc₁d : h.delta i₀ c₁ = 0 := by
        rw [← ht₁, ← h.sigmaDerivation_apply, Algebra.algebraMap_eq_smul_one, map_smul,
          (h.sigmaDerivation i₀).map_one, smul_zero]
      have hlead : x i₀ * (ι.toRingHom c₁ * monomial x (α' + Finsupp.single i 1)) =
          ι.toRingHom c₁ * monomial x (α + Finsupp.single i 1) := by
        rw [← mul_assoc, h.mul_ι_eq i₀ c₁, hc₁s, hc₁d, map_zero, add_zero, mul_assoc,
          mul_monomial_of_le x (fun m hm ↦ by
            rw [Finsupp.add_apply] at hm; rcases eq_or_ne m i with rfl | hmi
            · exact hi₀_lt.le
            · simp only [Finsupp.single_eq_of_ne hmi, add_zero] at hm; exact hi₀_le m hm),
          ← add_assoc, hα_eq]
      have hremw : rem ∈ skewWeightSubmodule h W (W * (α.degree + 1)) := by
        have ha1 : W * α.degree = W * α'.degree + W := by rw [← hdeg_α', mul_add, mul_one]
        have ha2 : W * (α.degree + 1) = W * α.degree + W := by rw [mul_add, mul_one]
        have ha3 : W * (α'.degree + 1) = W * α'.degree + W := by rw [mul_add, mul_one]
        refine Submodule.add_mem _ (hmono (by omega)
          (mem_skewWeightSubmodule_ι_mul h W 0 _ hd_deg.le hrem₁l.1))
          (Submodule.add_mem _ (hmono (by have := hWr0 i₀ i; omega)
            (mem_skewWeightSubmodule_ι_mul h W _ _ le_rfl (skewWeight_monomial_mem h W α')))
          (Submodule.sum_mem _ fun l _ ↦ hmono (by omega)
            (mem_skewWeightSubmodule_ι_mul h W W _ (hWrk i₀ i l) (hih l α' le_rfl).1)))
      refine ⟨h.mulVarCoeff i₀ i * c₁, rem, ⟨td * t₁, by rw [map_mul, htd, ht₁]⟩, ?_, hremw, ?_⟩
      · calc x i * monomial x α = (x i * x i₀) * monomial x α' := by rw [hmon_eq, mul_assoc]
          _ = ι.toRingHom (h.mulVarCoeff i₀ i) * (x i₀ * (x i * monomial x α')) +
                (ι.toRingHom (h.mulVarR0 i₀ i) * monomial x α' +
                  ∑ l : Fin n, ι.toRingHom (h.mulVarRk i₀ i l) * (x l * monomial x α')) := by
                rw [sub_eq_iff_eq_add'.mp (h.mul_var_eq i₀ i), add_mul, add_mul, Finset.sum_mul]
                simp only [mul_assoc]
          _ = ι.toRingHom (h.mulVarCoeff i₀ i * c₁) * monomial x (α + Finsupp.single i 1) +
                rem := by rw [hc₁e, mul_add, hlead, mul_add, ← mul_assoc, ← map_mul, add_assoc]
      · intro γ hγ; dsimp only [rem] at hγ
        rw [h.coords_add, h.coords_add, h.coords_finset_sum] at hγ
        rcases Finset.mem_union.mp (Finsupp.support_add hγ) with hA | hBC
        · rw [h.coords_ι_mul] at hA; exact hrem₁l.2 γ (Finsupp.support_smul hA)
        · rcases Finset.mem_union.mp (Finsupp.support_add hBC) with hB | hC
          · rw [h.coords_ι_mul_monomial] at hB
            obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hB); omega
          · obtain ⟨l, _, hγl⟩ := finsupp_exists_mem_support_of_sum hC; rw [h.coords_ι_mul] at hγl
            exact ((hih l α' le_rfl).2 γ (Finsupp.support_smul hγl)).trans (by omega)
    · refine ⟨1, 0, ⟨1, map_one _⟩, ?_, (skewWeightSubmodule h W _).zero_mem, by simp⟩
      rw [map_one, one_mul, add_zero, mul_monomial_of_le x (fun m hm ↦ by_contra fun hlt ↦
        hS ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt, hm⟩⟩), add_comm]

private lemma skewWeight_isRingFiltration (h : IsSkewPBWExtension ι.toRingHom n x)
    (hσ : ∀ (i : Fin n) (j : Fin r), (h.sigmaAlgHom i (MvPolynomial.X j)).totalDegree ≤ 1)
    (hd : ∀ i j : Fin n, h.mulVarCoeff i j ∈ Set.range (algebraMap k (MvPolynomial (Fin r) k)))
    (W : ℕ)
    (hWδ : ∀ i : Fin n, ∀ j : Fin r, (h.sigmaDerivation i (MvPolynomial.X j)).totalDegree ≤ W)
    (hWr0 : ∀ i j : Fin n, (h.mulVarR0 i j).totalDegree ≤ W)
    (hWrk : ∀ i j l : Fin n, (h.mulVarRk i j l).totalDegree ≤ W) :
    IsRingFiltration (skewWeightSubmodule h W)
      (Algebra.Filtration.prev (skewWeightSubmodule h W)) := by
  have hmono : Monotone (skewWeightSubmodule h W) := fun _ _ hmn _ ha α hα ↦ (ha α hα).trans hmn
  have hvmon (i : Fin n) (α : Fin n →₀ ℕ) :
      x i * monomial x α ∈ skewWeightSubmodule h W (W * (α.degree + 1)) := by
    obtain ⟨c, rem, ⟨t, ht⟩, hce, hrem, _⟩ :=
      skewWeight_var_mul_monomial h hσ hd W hWδ hWr0 hWrk α.degree α le_rfl i
    rw [hce]; refine (skewWeightSubmodule h W _).add_mem (fun γ hγ ↦ ?_) hrem
    rw [h.coords_ι_mul_monomial] at hγ ⊢
    obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hγ)
    rw [Finsupp.single_eq_same, ← ht, MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C,
      zero_add, map_add, Finsupp.degree_single]
  have hvmul (m : ℕ) (i : Fin n) {a : A} (ha : a ∈ skewWeightSubmodule h W m) :
      x i * a ∈ skewWeightSubmodule h W (m + W) := by
    have hasum : x i * a = (h.coords a).sum fun α q ↦
        ι.toRingHom (h.sigmaAlgHom i q) * (x i * monomial x α) +
          ι.toRingHom (h.sigmaDerivation i q) * monomial x α := by
      conv_lhs => rw [h.coords_spec a, Finsupp.mul_sum]
      exact Finsupp.sum_congr fun α _ ↦ by
        rw [← mul_assoc, h.mul_ι_eq i (h.coords a α), add_mul, mul_assoc, h.sigmaAlgHom_apply,
          h.sigmaDerivation_apply]
    rw [hasum, Finsupp.sum]; refine Submodule.sum_mem _ fun α hα ↦ Submodule.add_mem _ ?_ ?_
    · exact hmono (by have := ha α hα; rw [mul_add, mul_one]; omega)
        (mem_skewWeightSubmodule_ι_mul h W _ _ (mvPoly_sigma_totalDegree_le h hσ i _) (hvmon i α))
    · exact hmono (by have := ha α hα; omega)
        (mem_skewWeightSubmodule_ι_mul h W _ _ (mvPoly_delta_totalDegree_le h hσ i W (hWδ i) _)
          (skewWeight_monomial_mem h W α))
  have hmmul : ∀ (d : ℕ) (α : Fin n →₀ ℕ), α.degree = d → ∀ (m : ℕ) {b : A},
      b ∈ skewWeightSubmodule h W m → monomial x α * b ∈ skewWeightSubmodule h W (W * d + m) := by
    intro d; induction d with
    | zero =>
      intro α hαd m b hb
      have hα0 : α = 0 := Finsupp.ext fun j ↦ by_contra fun hj ↦ by
        have h1 : 1 ≤ α.degree := (Nat.pos_of_ne_zero hj).trans_le
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj))
        omega
      subst hα0; simpa using hb
    | succ d ih =>
      intro α hαd m b hb; have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hαd
      obtain ⟨_, _, _, _, hmon⟩ := finsupp_split_min x hα0; rw [hmon, mul_assoc]
      exact hmono (by rw [mul_add W d 1, mul_one]; omega)
        (hvmul (W * d + m) _ (ih _ (by omega) m hb))
  have _instGraded : SetLike.GradedMonoid (skewWeightSubmodule h W) :=
    { one_mem := fun α hα ↦ by
        rw [← map_one ι.toRingHom, h.coords_ι] at hα ⊢
        obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
        simp [MvPolynomial.totalDegree_one]
      mul_mem := fun {m₁ m₂ a b} ha hb ↦ by
        have hab : a * b = (h.coords a).sum fun α q ↦ ι.toRingHom q * (monomial x α * b) := by
          conv_lhs => rw [h.coords_spec a, Finsupp.sum_mul]
          exact Finsupp.sum_congr fun _ _ ↦ mul_assoc _ _ _
        rw [hab, Finsupp.sum]; refine Submodule.sum_mem _ fun α hα ↦
          hmono (by have := ha α hα; omega)
            (mem_skewWeightSubmodule_ι_mul h W _ _ le_rfl (hmmul α.degree α rfl m₂ hb)) }
  exact Algebra.Filtration.isRingFiltration hmono

private lemma skewWeight_finrank_le (h : IsSkewPBWExtension ι.toRingHom n x)
    (W : ℕ) (hW1 : 1 ≤ W) (m : ℕ) :
    Module.Finite k (skewWeightSubmodule h W m) ∧
      Module.finrank k (skewWeightSubmodule h W m) ≤ (m + 1) ^ (r + n) := by
  classical
  let B := {α : Fin n →₀ ℕ // α.degree ≤ m}
  let f : B → (Fin n → Fin (m + 1)) := fun α i ↦
    ⟨α.1 i, Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)) ((Finsupp.sum_fintype α.1 (fun _ e ↦ e) fun _ ↦ rfl).symm ▸ α.2))⟩
  have hf : Function.Injective f := fun _ _ hf ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg (fun g ↦ (g i : ℕ)) hf
  have _ : Finite B := Finite.of_injective f hf; let _instB : Fintype B := Fintype.ofFinite B
  have hB : Fintype.card B ≤ (m + 1) ^ n := by
    rw [← Nat.card_eq_fintype_card, ← show Nat.card (Fin n → Fin (m + 1)) = (m + 1) ^ n by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]]
    exact Nat.card_le_card_of_injective f hf
  let R_m := MvPolynomial.restrictTotalDegree (Fin r) k m
  have _ : Module.Finite k R_m := Module.Finite.of_injective
    (Submodule.inclusion (MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin r) k m))
    (Submodule.inclusion_injective _)
  have hRm : Module.finrank k R_m ≤ (m + 1) ^ r := by
    let e : ↥{s : Fin r →₀ ℕ | ∀ i, s i ≤ m} ≃ (Fin r → Fin (m + 1)) :=
      { toFun := fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
        invFun := fun g ↦ ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (g i : ℕ)),
          fun i ↦ by simpa using Nat.le_of_lt_succ (g i).isLt⟩
        left_inv := fun s ↦ Subtype.ext <| Finsupp.ext fun i ↦ by simp
        right_inv := fun g ↦ funext fun i ↦ Fin.ext (by simp) }
    exact (Submodule.finrank_mono
      (MvPolynomial.restrictTotalDegree_le_restrictDegree (Fin r) k m)).trans_eq
      ((Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport (R := k)
        {s : Fin r →₀ ℕ | ∀ i, s i ≤ m})).trans (by
        rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]))
  let Φ : (B → R_m) →ₗ[k] A :=
    { toFun := fun g ↦ ∑ α : B, ι (g α).1 * monomial x α.1
      map_add' := fun _ _ ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  have hle : skewWeightSubmodule h W m ≤ LinearMap.range Φ := fun a ha ↦ by
    refine ⟨fun α ↦ ⟨h.coords a α.1, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      by_cases hα : α.1 ∈ (h.coords a).support
      · exact le_trans (Nat.le_add_right _ _) (ha α.1 hα)
      · rw [Finsupp.notMem_support_iff.mp hα, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _⟩, ?_⟩
    change ∑ α : B, ι.toRingHom (h.coords a α.1) * monomial x α.1 = a
    conv_rhs => rw [h.coords_spec a, Finsupp.sum]
    have hsub : (h.coords a).support ⊆ Finset.univ.image (fun α : B ↦ α.1) := fun α hα ↦
      Finset.mem_image.mpr ⟨⟨α, (Nat.le_mul_of_pos_left α.degree hW1).trans
        ((Nat.le_add_left _ _).trans (ha α hα))⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.sum_image (f := fun α ↦ ι.toRingHom (h.coords a α) * monomial x α)
      (fun _ _ _ _ h12 ↦ Subtype.ext h12)]
    exact (Finset.sum_subset hsub fun α _ hna ↦ by
      rw [Finsupp.notMem_support_iff.mp hna, map_zero, zero_mul]).symm
  refine ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _),
    ?_⟩
  calc Module.finrank k (skewWeightSubmodule h W m)
      ≤ Module.finrank k (LinearMap.range Φ) := Submodule.finrank_mono hle
    _ ≤ Module.finrank k (B → R_m) := LinearMap.finrank_range_le Φ
    _ = Fintype.card B * Module.finrank k R_m := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (m + 1) ^ n * (m + 1) ^ r := Nat.mul_le_mul hB hRm
    _ = (m + 1) ^ (r + n) := by rw [← pow_add, add_comm n r]

private lemma skewWeight_lower_bound (h : IsSkewPBWExtension ι.toRingHom n x) :
    let V : Submodule k A := Submodule.span k
      ({(1 : A)} ∪ Set.range (fun j : Fin r ↦ ι (MvPolynomial.X j)) ∪ Set.range x)
    ∀ m : ℕ, (m / (r + n) + 1) ^ (r + n) ≤ Module.finrank k ↑(V ^ m) := by
  classical
  intro V m; have h1V : (1 : A) ∈ V := Submodule.subset_span (Or.inl (Or.inl rfl))
  have hmv (β : Fin r →₀ ℕ) : ι (MvPolynomial.monomial β 1) ∈ V ^ (β.sum fun _ e ↦ e) := by
    induction β using Finsupp.induction with
    | zero =>
      rw [Finsupp.sum_zero_index, pow_zero, MvPolynomial.monomial_zero', map_one, map_one]
      exact Submodule.one_le.mp le_rfl
    | single_add j e β' _ _ ih =>
      rw [show MvPolynomial.monomial (Finsupp.single j e + β') (1 : k) =
          MvPolynomial.X j ^ e * MvPolynomial.monomial β' 1 by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul],
        map_mul, map_pow, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, pow_add]
      exact Submodule.mul_mem_mul
        (Submodule.pow_mem_pow V (Submodule.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))) e) ih
  have hpbw (α : Fin n →₀ ℕ) : monomial x α ∈ V ^ α.degree := by
    have hl : ∀ l : List (Fin n), (l.map fun i ↦ x i ^ α i).prod ∈ V ^ (l.map α).sum := by
      intro l; induction l with
      | nil => simp only [List.map_nil, List.prod_nil, List.sum_nil, pow_zero]
               exact Submodule.one_le.mp le_rfl
      | cons i l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
        exact Submodule.mul_mem_mul
          (Submodule.pow_mem_pow V (Submodule.subset_span (Or.inr ⟨i, rfl⟩)) _) ih
    have hs : (List.ofFn fun i ↦ α i).sum = α.degree := by
      rw [List.sum_ofFn]; exact (Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)).symm
    rw [monomial_def, ← hs]; simpa [List.map_ofFn] using hl (List.ofFn id)
  let cLin : A →ₗ[k] ((Fin n →₀ ℕ) →₀ MvPolynomial (Fin r) k) :=
    { toFun := h.coords
      map_add' := h.coords_add
      map_smul' := fun t a ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, ← ι.commutes t,
          show ι (algebraMap k _ t) = ι.toRingHom (algebraMap k _ t) from rfl, h.coords_ι_mul]
        ext α; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  let B := Fin (r + n) → Fin (m / (r + n) + 1)
  let toIdx : B → (Σ _ : Fin n →₀ ℕ, Fin r →₀ ℕ) := fun f ↦
    ⟨Finsupp.equivFunOnFinite.symm (fun i ↦ (f (Fin.natAdd r i) : ℕ)),
      Finsupp.equivFunOnFinite.symm (fun j ↦ (f (Fin.castAdd n j) : ℕ))⟩
  have htoIdx : Function.Injective toIdx := fun _ _ hf ↦ funext fun l ↦ Fin.ext <| by
    by_cases hl : l.1 < r
    · simpa [toIdx] using congrArg (fun p : (Σ _ : Fin n →₀ ℕ, Fin r →₀ ℕ) ↦ p.2 ⟨l.1, hl⟩) hf
    · simpa [toIdx, Nat.add_sub_cancel' (not_lt.mp hl)] using congrArg
        (fun p : (Σ _ : Fin n →₀ ℕ, Fin r →₀ ℕ) ↦
          p.1 ⟨l.1 - r, Nat.sub_lt_left_of_lt_add (not_lt.mp hl) l.2⟩) hf
  let vec : B → ↑(V ^ m) := fun f ↦
    have hdeg : ((toIdx f).2.sum fun _ e ↦ e) + (toIdx f).1.degree ≤ m := by
      have h1 : ((toIdx f).2.sum fun _ e ↦ e) = ∑ j : Fin r, (f (Fin.castAdd n j) : ℕ) := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [toIdx]
      have h2 : (toIdx f).1.degree = ∑ i : Fin n, (f (Fin.natAdd r i) : ℕ) := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [toIdx]
      rw [h1, h2, ← Fin.sum_univ_add (fun l : Fin (r + n) ↦ (f l : ℕ))]
      calc ∑ l : Fin (r + n), (f l : ℕ) ≤ ∑ _ : Fin (r + n), (m / (r + n)) :=
            Finset.sum_le_sum fun l _ ↦ Nat.le_of_lt_succ (f l).isLt
        _ = (r + n) * (m / (r + n)) := by simp
        _ ≤ m := Nat.mul_div_le m (r + n)
    ⟨ι (MvPolynomial.monomial (toIdx f).2 1) * monomial x (toIdx f).1,
      pow_le_pow_right' (Submodule.one_le.mpr h1V) hdeg
        (by rw [pow_add]; exact Submodule.mul_mem_mul (hmv _) (hpbw _))⟩
  have hli : LinearIndependent k vec := by
    refine LinearIndependent.of_comp (cLin.comp (Submodule.subtype (V ^ m))) ?_
    rw [show (cLin.comp (Submodule.subtype (V ^ m))) ∘ vec = (fun ix : (Σ _ : Fin n →₀ ℕ,
        Fin r →₀ ℕ) ↦ Finsupp.single ix.fst (MvPolynomial.monomial ix.snd (1 : k))) ∘ toIdx from
      funext fun f ↦ h.coords_ι_mul_monomial (MvPolynomial.monomial (toIdx f).2 1) (toIdx f).1]
    exact (Finsupp.linearIndependent_single (fun (_ : Fin n →₀ ℕ) (β : Fin r →₀ ℕ) ↦
      MvPolynomial.monomial β (1 : k)) fun _ ↦
      (MvPolynomial.basisMonomials (Fin r) k).linearIndependent).comp toIdx htoIdx
  have hVfin : Module.Finite k V := Module.Finite.span_of_finite k
    (((Set.finite_singleton (1 : A)).union
      (Set.finite_range fun j : Fin r ↦ ι (MvPolynomial.X j))).union (Set.finite_range x))
  have _ := Algebra.finite_pow hVfin m
  calc (m / (r + n) + 1) ^ (r + n) = Fintype.card B := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ ≤ Module.finrank k ↑(V ^ m) := hli.fintype_card_le_finrank

end MvPolyGK

/-- Exact Gelfand–Kirillov dimension of a skew PBW extension over `MvPolynomial (Fin r) k`
under affine twist degrees and constant `d_{i,j}`. -/
theorem gkDim_eq_of_mvPolynomial {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {r n : ℕ} {ι : MvPolynomial (Fin r) k →ₐ[k] A} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (hσ : ∀ (i : Fin n) (j : Fin r), (h.sigmaAlgHom i (MvPolynomial.X j)).totalDegree ≤ 1)
    (hd : ∀ i j : Fin n, h.mulVarCoeff i j ∈ Set.range (algebraMap k (MvPolynomial (Fin r) k))) :
    Algebra.gkDim k A = ((r + n : ℕ) : EReal) := by
  classical
  let Dδ := Finset.univ.sup fun q : Fin n × Fin r ↦
    (h.sigmaDerivation q.1 (MvPolynomial.X q.2)).totalDegree
  let Dr0 := Finset.univ.sup fun q : Fin n × Fin n ↦ (h.mulVarR0 q.1 q.2).totalDegree
  let Drk := Finset.univ.sup fun q : Fin n × Fin n × Fin n ↦
    (h.mulVarRk q.1 q.2.1 q.2.2).totalDegree
  let W := max 1 (max Dδ (max Dr0 Drk))
  have hW1 : 1 ≤ W := le_max_left 1 _
  have hWδ (i : Fin n) (j : Fin r) : (h.sigmaDerivation i (MvPolynomial.X j)).totalDegree ≤ W :=
    (Finset.le_sup (f := fun q : Fin n × Fin r ↦
      (h.sigmaDerivation q.1 (MvPolynomial.X q.2)).totalDegree) (Finset.mem_univ (i, j))).trans
      ((le_max_left _ _).trans (le_max_right 1 _))
  have hWr0 (i j : Fin n) : (h.mulVarR0 i j).totalDegree ≤ W :=
    (Finset.le_sup (f := fun q : Fin n × Fin n ↦ (h.mulVarR0 q.1 q.2).totalDegree)
      (Finset.mem_univ (i, j))).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
  have hWrk (i j l : Fin n) : (h.mulVarRk i j l).totalDegree ≤ W :=
    (Finset.le_sup (f := fun q : Fin n × Fin n × Fin n ↦
      (h.mulVarRk q.1 q.2.1 q.2.2).totalDegree) (Finset.mem_univ (i, j, l))).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 1 _)))
  have hmono : Monotone (skewWeightSubmodule h W) := fun _ _ hmn _ ha α hα ↦ (ha α hα).trans hmn
  have _instFilt := skewWeight_isRingFiltration h hσ hd W hWδ hWr0 hWrk
  have _instExh : Algebra.Filtration.IsExhaustive (skewWeightSubmodule h W) :=
    (Algebra.Filtration.isExhaustive_iff_forall_exists_mem hmono).mpr fun a ↦
      ⟨(h.coords a).support.sup fun α ↦ (h.coords a α).totalDegree + W * α.degree,
        fun α hα ↦ Finset.le_sup (f := fun α ↦ (h.coords a α).totalDegree + W * α.degree) hα⟩
  have hF : ∀ m : ℕ, Module.Finite k (skewWeightSubmodule h W m) :=
    fun m ↦ (skewWeight_finrank_le h W hW1 m).1
  let V : Submodule k A := Submodule.span k
    ({(1 : A)} ∪ Set.range (fun j : Fin r ↦ ι (MvPolynomial.X j)) ∪ Set.range x)
  have _ : Module.Finite k V := Module.Finite.span_of_finite k
    (((Set.finite_singleton (1 : A)).union
      (Set.finite_range fun j : Fin r ↦ ι (MvPolynomial.X j))).union (Set.finite_range x))
  have hup : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (Module.finrank k (skewWeightSubmodule h W m) : ℝ) ≤ C * (m : ℝ) ^ ((r + n : ℕ) : ℝ) := by
    refine ⟨(2 : ℝ) ^ (r + n), pow_pos (by norm_num) _, fun m hm ↦ ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    calc (Module.finrank k (skewWeightSubmodule h W m) : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) ^ (r + n) := by exact_mod_cast (skewWeight_finrank_le h W hW1 m).2
      _ ≤ (2 * (m : ℝ)) ^ (r + n) := by gcongr; push_cast; linarith
      _ = (2 : ℝ) ^ (r + n) * (m : ℝ) ^ ((r + n : ℕ) : ℝ) := by rw [mul_pow, Real.rpow_natCast]
  let d : ℕ := r + n; let C_low : ℝ := ((max (d : ℝ) 1) ^ d)⁻¹
  have hmp : (0 : ℝ) < max (d : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlo : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      C * (m : ℝ) ^ ((r + n : ℕ) : ℝ) ≤ (Module.finrank k ↑(V ^ m) : ℝ) := by
    refine ⟨C_low, inv_pos.mpr (pow_pos hmp d), fun m _ ↦ ?_⟩
    have hln : ((m / d + 1 : ℕ) : ℝ) ^ d ≤ (Module.finrank k ↑(V ^ m) : ℝ) := by
      exact_mod_cast skewWeight_lower_bound h m
    rcases Nat.eq_zero_or_pos d with hd0 | hdp
    · have hd0' : r + n = 0 := hd0; simpa [C_low, hd0, hd0'] using hln
    · have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hdp
      have hlt : (m : ℝ) < (d : ℝ) * ((m / d + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ m hdp
      have hdv : (m : ℝ) / max (d : ℝ) 1 ≤ ((m / d + 1 : ℕ) : ℝ) := by
        rw [max_eq_left hd1]
        exact (div_le_iff₀ (zero_lt_one.trans_le hd1)).mpr (by rw [mul_comm]; exact hlt.le)
      have hpw : C_low * (m : ℝ) ^ ((d : ℕ) : ℝ) ≤ ((m / d + 1 : ℕ) : ℝ) ^ d := by
        dsimp only [C_low]; rw [Real.rpow_natCast, ← inv_pow, mul_comm, ← mul_pow, ← div_eq_mul_inv]
        exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg m) hmp.le) hdv d
      exact hpw.trans hln
  simpa using Algebra.gkDim_eq_of_filtration (skewWeightSubmodule h W) hF V
    (Submodule.subset_span (Or.inl (Or.inl rfl))) (Nat.cast_nonneg (r + n)) hup hlo

/-- Exact Gelfand–Kirillov dimension of a skew PBW extension over `Polynomial k`. -/
theorem gkDim_eq_of_polynomial {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {n : ℕ} {ι : Polynomial k →ₐ[k] A} {x : Fin n → A}
    (h : IsSkewPBWExtension ι.toRingHom n x)
    (hσ : ∀ i : Fin n, (h.sigmaAlgHom i Polynomial.X).natDegree ≤ 1)
    (hd : ∀ i j : Fin n, h.mulVarCoeff i j ∈ Set.range (algebraMap k (Polynomial k))) :
    Algebra.gkDim k A = ((n + 1 : ℕ) : EReal) := by
  classical
  let e : Polynomial k ≃ₐ[k] MvPolynomial (Fin 1) k :=
    AlgEquiv.ofAlgHom (Polynomial.aeval (MvPolynomial.X 0))
      (MvPolynomial.aeval fun _ : Fin 1 ↦ Polynomial.X)
      (MvPolynomial.algHom_ext fun j ↦ by obtain rfl := Fin.eq_zero j; simp)
      (Polynomial.algHom_ext <| by simp)
  let ι' : MvPolynomial (Fin 1) k →ₐ[k] A := ι.comp e.symm.toAlgHom
  let h' : IsSkewPBWExtension ι'.toRingHom n x := h.compRingEquiv e.symm.toRingEquiv
  have hσ' : ∀ (i : Fin n) (j : Fin 1), (h'.sigmaAlgHom i (MvPolynomial.X j)).totalDegree ≤ 1 := by
    intro i j; obtain rfl := Fin.eq_zero j
    have hX : e.symm (MvPolynomial.X 0) = Polynomial.X := by simp [e]
    have hsig : h'.sigmaAlgHom i (MvPolynomial.X 0) = e (h.sigmaAlgHom i Polynomial.X) := by
      have hrel : x i * ι'.toRingHom (MvPolynomial.X 0) =
          ι'.toRingHom (e (h.sigmaAlgHom i Polynomial.X)) * x i +
            ι'.toRingHom (e (h.delta i Polynomial.X)) := by
        change x i * ι.toRingHom (e.symm (MvPolynomial.X 0)) = _
        rw [hX, h.mul_ι_eq i Polynomial.X]; simp [ι']
      exact by rw [h'.sigmaAlgHom_apply]; exact ((h'.mul_coeff_unique i hrel).1).symm
    rw [hsig]
    have hsum : e (h.sigmaAlgHom i Polynomial.X) =
        ∑ d ∈ (h.sigmaAlgHom i Polynomial.X).support,
          MvPolynomial.monomial (Finsupp.single 0 d) ((h.sigmaAlgHom i Polynomial.X).coeff d) := by
      conv_lhs => rw [(h.sigmaAlgHom i Polynomial.X).as_sum_support, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial.symm, map_mul, map_pow]
      dsimp only [e, AlgEquiv.ofAlgHom_apply]; simp [MvPolynomial.C_mul_X_pow_eq_monomial]
    rw [hsum]
    exact (mvPoly_totalDegree_sum_le _ _ _ fun d hd ↦
      (MvPolynomial.totalDegree_monomial_le _ _).trans
        (by simpa using Polynomial.le_natDegree_of_mem_supp d hd)).trans (hσ i)
  have hd' : ∀ i j : Fin n,
      h'.mulVarCoeff i j ∈ Set.range (algebraMap k (MvPolynomial (Fin 1) k)) := by
    intro i j; obtain ⟨t, ht⟩ := hd i j
    have heq : h'.mulVarCoeff i j = e (h.mulVarCoeff i j) := by
      have hrel : x j * x i - ι'.toRingHom (e (h.mulVarCoeff i j)) * (x i * x j) =
          ι'.toRingHom (e (h.mulVarR0 i j)) +
            ∑ l : Fin n, ι'.toRingHom (e (h.mulVarRk i j l)) * x l := by
        simpa [ι'] using h.mul_var_eq i j
      exact (h'.eq_mulVarCoeff_of_isDedekindFinite ((h'.isMulVarCoeff_def _ _ _).symm ▸
        ⟨fun h0 ↦ h.mulVarCoeff_ne_zero i j (e.injective (h0.trans (map_zero e).symm)),
          e (h.mulVarR0 i j), fun l ↦ e (h.mulVarRk i j l), hrel⟩)).symm
    rw [heq, ← ht, e.commutes t]; exact ⟨t, rfl⟩
  simpa [Nat.add_comm 1 n] using h'.gkDim_eq_of_mvPolynomial hσ' hd'

end GelfandKirillov

end IsSkewPBWExtension

section WeylWitness

open TauCeti (OreExtension)
open TauCeti.OreExtension

theorem weylAlgebra_gkDim :
    let weylDeriv : TauCeti.SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ)) :=
      { toFun := Polynomial.derivative
        map_add' := fun _ _ ↦ Polynomial.derivative_add
        map_smul' := fun _ _ ↦ by simp
        leibniz' := fun p q ↦ by
          change Polynomial.derivative (p * q) =
            (AlgHom.id ℚ (Polynomial ℚ) p) * Polynomial.derivative q + Polynomial.derivative p * q
          rw [AlgHom.id_apply, Polynomial.derivative_mul, add_comm]
        map_one' := Polynomial.derivative_one }
    Algebra.gkDim ℚ (OreExtension (AlgHom.id ℚ (Polynomial ℚ)) weylDeriv) = 2 := by
  intro weylDeriv
  let h := oreExtension_isSkewPBWExtension
    (AlgHom.id ℚ (Polynomial ℚ)) Function.injective_id weylDeriv
  have hσ (i : Fin 1) : (h.sigmaAlgHom i Polynomial.X).natDegree ≤ 1 := by
    obtain rfl := Fin.eq_zero i
    have hrel : (X : OreExtension (AlgHom.id ℚ (Polynomial ℚ)) weylDeriv) * CAlgHom Polynomial.X =
        CAlgHom (AlgHom.id ℚ (Polynomial ℚ) Polynomial.X) * X +
          CAlgHom (weylDeriv Polynomial.X) := by
      rw [CAlgHom_eq_C, CAlgHom_eq_C, CAlgHom_eq_C, X_mul_C]
    rw [h.sigmaAlgHom_apply, ← (h.mul_coeff_unique 0 hrel).1, AlgHom.id_apply,
      Polynomial.natDegree_X]
  have hd (i j : Fin 1) : h.mulVarCoeff i j ∈ Set.range (algebraMap ℚ (Polynomial ℚ)) := by
    obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    rw [h.mulVarCoeff_diag]; exact ⟨1, map_one _⟩
  simpa using h.gkDim_eq_of_polynomial
    (ι := CAlgHom (σ := AlgHom.id ℚ (Polynomial ℚ)) (δ := weylDeriv)) hσ hd


end WeylWitness

end SkewPBW
