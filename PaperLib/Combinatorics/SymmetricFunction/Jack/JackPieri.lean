/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackNormPositivity

/-!
# Jack Pieri Positivity and Kerov–Okounkov–Olshanski Skew-Jack Positivity

For $\theta > 0$, this module proves positivity of the dual Pieri multiplication
$e_r \cdot P_\mu(\cdot; \theta)$ in the symmetric Jack basis via Knop–Sahi shift-operator
symmetrization, transfers it through Macdonald's $\omega_\theta$ duality to 1-variable
skew-Jack positivity $Q_{\lambda/\mu}(\Alpha(1); \theta) \ge 0$, and deduces full
skew-Jack-positivity and Jack-positivity for every Thoma specialization
$\rho_\omega$ ($\omega \in \Omega$).

## Main declarations

- `TauCeti.knopSahiPhi_pow_of_isSymmetric`, `TauCeti.symmetrizePoly_prod_X_mul_of_isSymmetric`:
  iterated action of the Knop–Sahi shift operator $\Phi$ on symmetric polynomials and
  $S_N$-symmetrization of squarefree monomial multiples into `MvPolynomial.esymm`.
- `TauCeti.exists_esymm_mul_jackPolyPart_eq_sum_nonneg`,
  `TauCeti.stableJackPBasis_repr_stableSymmetricMul_stableEsymm_nonneg`,
  `TauCeti.SymmetricFunction.jackInner_stableJackQ_esymm_mul_stableJackP_nonneg`:
  finite-alphabet and stable 1-variable dual Jack Pieri positivity.
- `TauCeti.stableJackP_ones`, `TauCeti.SymmetricFunction.stableJackP_ones`:
  identification $P_{(1^r)}(\cdot; \theta) = e_r$ for all $\theta > 0$.
- `TauCeti.SymmetricFunction.thomaSpec_pureAlpha_singleton_one_skewJackQ_nonneg`,
  `TauCeti.SymmetricFunction.isSkewJackPositive_pureAlpha`,
  `TauCeti.SymmetricFunction.isSkewJackPositive_pureBeta`,
  `TauCeti.SymmetricFunction.isSkewJackPositive_plancherel`,
  `TauCeti.SymmetricFunction.isSkewJackPositive_thomaSpec`,
  `TauCeti.SymmetricFunction.isJackPositive_thomaSpec`:
  unconditional skew-Jack-positivity and Jack-positivity for all Thoma specializations,
  together with `specUnion` and `specNSmul` closure on Thoma specializations.

## Source correspondence

- Knop–Sahi (1997), *A recursion and a combinatorial formula for Jack polynomials*,
  Invent. Math. 128 (shift-operator proof of dual Pieri positivity).
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial
open PaperLib (stableJackInner_comm)

/-! ### 1. Knop–Sahi Shift Iteration and $S_N$-Symmetrization of Squarefree Monomials -/

section ShiftSymmetrization

private lemma fin_sub_one_val {N : ℕ} [NeZero N] {j : Fin N} (hj : 1 ≤ j.1) :
    (j - 1 : Fin N).1 = j.1 - 1 := by
  have h1 : 1 < N := lt_of_le_of_lt hj j.isLt
  have hval1 : (1 : Fin N).1 = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt h1
  rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [hval1]; exact hj)), hval1]

private lemma rename_sub_one_of_isSymmetric {N : ℕ} [NeZero N] {f : MvPolynomial (Fin N) ℝ}
    (hf : f.IsSymmetric) :
    MvPolynomial.rename (fun k : Fin N ↦ k - 1) f = f :=
  hf (Equiv.subRight (1 : Fin N))

private lemma esymm_eq_sum_prod_X {N : ℕ} (k : ℕ) :
    esymm (Fin N) ℝ k = ∑ s ∈ (univ : Finset (Fin N)).powersetCard k, ∏ j ∈ s, X j := by
  have hmon : ∀ s : Finset (Fin N),
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) (1 : ℝ) = ∏ j ∈ s, X j := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]
  rw [esymm_eq_sum_monomial]
  exact Finset.sum_congr rfl fun s _ ↦ hmon s

/-- Iterating the Knop–Sahi shift operator $\Phi$ $r$ times ($r \le N$) on a symmetric polynomial
$f \in \mathbb{R}[x_0, \dots, x_{N-1}]$ multiplies $f$ by the trailing squarefree monomial
$\prod_{j = N - r}^{N - 1} x_j$. -/
theorem knopSahiPhi_pow_of_isSymmetric {N : ℕ} [NeZero N] {r : ℕ} (hr : r ≤ N)
    {f : MvPolynomial (Fin N) ℝ} (hf : f.IsSymmetric) :
    ((knopSahiPhi (R := ℝ) N) ^ r) f =
      (∏ j ∈ univ.filter (fun j : Fin N ↦ N - r ≤ j.1), X j) * f := by
  induction r with
  | zero =>
    have hempty : univ.filter (fun j : Fin N ↦ N - 0 ≤ j.1) = ∅ := by
      ext j
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, Nat.sub_zero, not_le]
      exact j.isLt
    rw [pow_zero, one_apply_eq_self, hempty, Finset.prod_empty, one_mul]
  | succ r ih =>
    have hr' : r ≤ N := Nat.le_of_succ_le hr
    rw [pow_succ', mul_apply_eq_comp, ih hr', knopSahiPhi_apply, map_mul,
      rename_sub_one_of_isSymmetric hf, map_prod, ← mul_assoc]
    congr 1
    let S := univ.filter (fun j : Fin N ↦ N - r ≤ j.1)
    let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
    have hprod_eq : ∏ j ∈ S, MvPolynomial.rename (fun k : Fin N ↦ k - 1) (X j) =
        ∏ j ∈ S.image (fun k : Fin N ↦ k - 1), (X j : MvPolynomial (Fin N) ℝ) := by
      have hinj : Function.Injective (fun k : Fin N ↦ k - 1) :=
        (Equiv.subRight (1 : Fin N)).injective
      rw [Finset.prod_image (fun a _ b _ h ↦ hinj h)]
      exact Finset.prod_congr rfl fun j _ ↦ rename_X _ j
    rw [hprod_eq]
    have hnotmem : last ∉ S.image (fun k : Fin N ↦ k - 1) := by
      rw [mem_image]
      rintro ⟨j, hj, hjl⟩
      have hj_pos : 1 ≤ j.1 := by
        have hle := (mem_filter.mp hj).2
        omega
      have hv := congrArg Fin.val hjl
      rw [fin_sub_one_val hj_pos] at hv
      have := j.isLt
      dsimp [last] at hv
      omega
    rw [← Finset.prod_insert hnotmem]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext x
    simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and, S]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · dsimp [last]; omega
      · have hj_pos : 1 ≤ j.1 := by omega
        rw [fin_sub_one_val hj_pos]
        omega
    · intro hx
      by_cases hxl : x = last
      · exact Or.inl hxl
      · right
        have hx_lt : x.1 + 1 < N := by
          have := x.isLt
          have hne : x.1 ≠ N - 1 := fun h ↦ hxl (Fin.ext h)
          omega
        refine ⟨⟨x.1 + 1, hx_lt⟩, by dsimp; omega, ?_⟩
        ext
        rw [fin_sub_one_val (by dsimp; omega)]
        dsimp

private lemma card_filter_ge_sub (N : ℕ) {r : ℕ} (hr : r ≤ N) :
    (univ.filter (fun j : Fin N ↦ N - r ≤ j.1)).card = r := by
  conv_rhs => rw [← Finset.card_range r]
  refine Finset.card_bij (fun (j : Fin N) _ ↦ j.1 - (N - r)) (fun j hj ↦ ?_)
    (fun a ha b hb hab ↦ ?_) (fun k hk ↦ ?_)
  · rw [mem_filter] at hj
    rw [mem_range]
    have := j.isLt
    omega
  · rw [mem_filter] at ha hb
    exact Fin.ext (by omega)
  · rw [mem_range] at hk
    refine ⟨⟨N - r + k, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, ?_⟩
    dsimp
    omega

private lemma exists_perm_image_eq {N : ℕ} {S T : Finset (Fin N)} (h : S.card = T.card) :
    ∃ τ : Equiv.Perm (Fin N), S.image τ = T := by
  have h1 : Fintype.card {x : Fin N // x ∈ S} = Fintype.card {x : Fin N // x ∈ T} := by
    simp [h]
  have h2 : Fintype.card {x : Fin N // x ∉ S} = Fintype.card {x : Fin N // x ∉ T} := by
    simp [Fintype.card_subtype_compl, h]
  let e1 : {x : Fin N // x ∈ S} ≃ {x : Fin N // x ∈ T} := Fintype.equivOfCardEq h1
  let e2 : {x : Fin N // x ∉ S} ≃ {x : Fin N // x ∉ T} := Fintype.equivOfCardEq h2
  let τ : Equiv.Perm (Fin N) :=
    (Equiv.sumCompl (· ∈ S)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨τ, ?_⟩
  ext y
  rw [mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hτ : τ x = (e1 ⟨x, hx⟩ : Fin N) := by
      simp [τ, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hτ]
    exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩ : Fin N), (e1.symm ⟨y, hy⟩).2, ?_⟩
    have hτ : τ (e1.symm ⟨y, hy⟩ : Fin N) = (e1 (e1.symm ⟨y, hy⟩) : Fin N) := by
      simp [τ, Equiv.sumCompl_symm_apply_of_pos (e1.symm ⟨y, hy⟩).2]
    rw [hτ, Equiv.apply_symm_apply]

private lemma card_filter_perm_image_eq {N : ℕ} {S T : Finset (Fin N)} (h : S.card = T.card) :
    (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ S.image σ = T)).card =
      (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ S.image σ = S)).card := by
  obtain ⟨τ, hτ⟩ := exists_perm_image_eq h
  refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) (fun σ hσ ↦ ?_)
    (fun a _ b _ hab ↦ mul_left_cancel hab) (fun σ hσ ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    have himg : S.image (⇑(τ⁻¹ * σ)) = (S.image σ).image (⇑τ⁻¹) := by
      rw [Finset.image_image]; rfl
    rw [himg, hσ, ← hτ, Finset.image_image]
    have hid : (⇑τ⁻¹ ∘ ⇑τ : Fin N → Fin N) = id := funext fun x ↦ τ.symm_apply_apply x
    rw [hid, Finset.image_id]
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    refine ⟨τ * σ, ?_, by simp⟩
    have himg : S.image (⇑(τ * σ)) = (S.image σ).image τ := by
      rw [Finset.image_image]; rfl
    rw [himg, hσ, hτ]

/-- $S_N$-symmetrization of a squarefree monomial of degree $r$ times a symmetric polynomial
yields $\binom{N}{r}^{-1} e_r(x_0, \dots, x_{N-1}) \cdot f$. -/
theorem symmetrizePoly_prod_X_mul_of_isSymmetric {N r : ℕ} {S : Finset (Fin N)}
    (hS : S.card = r) {f : MvPolynomial (Fin N) ℝ} (hf : f.IsSymmetric) :
    symmetrizePoly N ((∏ j ∈ S, X j) * f) =
      ((N.choose r : ℝ)⁻¹) • (esymm (Fin N) ℝ r * f) := by
  rw [symmetrizePoly_def]
  have hsum : ∑ σ : Equiv.Perm (Fin N), MvPolynomial.rename σ ((∏ j ∈ S, X j) * f) =
      (∑ σ : Equiv.Perm (Fin N), ∏ j ∈ S.image σ, (X j : MvPolynomial (Fin N) ℝ)) * f := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_mul, hf σ, map_prod,
      Finset.prod_image (fun a _ b _ h ↦ σ.injective h)]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ rename_X _ j
  rw [hsum]
  let P := (univ : Finset (Fin N)).powersetCard r
  have hmaps : ∀ σ ∈ (univ : Finset (Equiv.Perm (Fin N))), S.image σ ∈ P := fun σ _ ↦
    mem_powersetCard.mpr ⟨subset_univ _, by
      rw [Finset.card_image_of_injective _ σ.injective, hS]⟩
  set c := (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ S.image σ = S)).card
  have hfib : ∑ σ : Equiv.Perm (Fin N), ∏ j ∈ S.image σ, (X j : MvPolynomial (Fin N) ℝ) =
      (c : ℝ) • esymm (Fin N) ℝ r := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hinner : ∀ T ∈ P,
        (∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin N) ↦ S.image σ = T),
          ∏ j ∈ S.image σ, (X j : MvPolynomial (Fin N) ℝ)) =
        (c : ℝ) • ∏ j ∈ T, X j := fun T hT ↦ by
      have hcardT : S.card = T.card := by rw [hS, (mem_powersetCard.mp hT).2]
      have hcongr : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm (Fin N) ↦ S.image σ = T),
          ∏ j ∈ S.image σ, (X j : MvPolynomial (Fin N) ℝ) =
          ∑ _σ ∈ univ.filter (fun σ : Equiv.Perm (Fin N) ↦ S.image σ = T),
            ∏ j ∈ T, (X j : MvPolynomial (Fin N) ℝ) :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(mem_filter.mp hσ).2]
      rw [hcongr, Finset.sum_const, card_filter_perm_image_eq hcardT, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [Finset.sum_congr rfl hinner, ← Finset.smul_sum, esymm_eq_sum_prod_X]
  have hcard_eq : N.factorial = N.choose r * c := by
    have h1 := Finset.card_eq_sum_card_fiberwise hmaps
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    have h2 : ∑ T ∈ P, (univ.filter (fun σ : Equiv.Perm (Fin N) ↦ S.image σ = T)).card =
        ∑ _T ∈ P, c := Finset.sum_congr rfl fun T hT ↦
      card_filter_perm_image_eq (by rw [hS, (mem_powersetCard.mp hT).2])
    rw [h2, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin] at h1
    exact h1
  have hrN : r ≤ N := by
    calc r = S.card := hS.symm
      _ ≤ (univ : Finset (Fin N)).card := Finset.card_le_univ S
      _ = N := by simp
  have hch_ne : (N.choose r : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hrN).ne'
  have hfac_ne : (N.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hratio : (N.factorial : ℝ)⁻¹ * (c : ℝ) = (N.choose r : ℝ)⁻¹ := by
    have hcast : (N.factorial : ℝ) = (N.choose r : ℝ) * (c : ℝ) := by exact_mod_cast hcard_eq
    rw [hcast, mul_inv, mul_assoc, inv_mul_cancel₀, mul_one]
    intro hc0
    rw [hc0, mul_zero] at hcast
    exact hfac_ne hcast
  rw [hfib, smul_mul_assoc, smul_smul, hratio]

end ShiftSymmetrization

/-! ### 2. Finite-Alphabet and Stable Dual Jack Pieri Positivity -/

section JackPieriPositivity

private lemma knopSahiPhi_pow_nonsymmJack {N : ℕ} [NeZero N] {θ : ℝ} (hθ : 0 < θ)
    (r : ℕ) (η : Fin N → ℕ) :
    ((knopSahiPhi (R := ℝ) N) ^ r) (nonsymmJack N θ η) =
      nonsymmJack N θ (knopSahiComp^[r] η) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, knopSahiPhi_nonsymmJack hθ,
      Function.iterate_succ_apply']

private lemma sum_knopSahiComp {N : ℕ} [NeZero N] (η : Fin N → ℕ) :
    ∑ k : Fin N, knopSahiComp η k = (∑ k : Fin N, η k) + 1 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  rw [← Finset.add_sum_erase univ (fun k ↦ knopSahiComp η k) (mem_univ last),
    knopSahiComp_last]
  have hshift : ∑ k ∈ univ.erase last, knopSahiComp η k =
      ∑ k ∈ univ.erase last, η (k + 1) :=
    Finset.sum_congr rfl fun k hk ↦ knopSahiComp_of_ne_last η (mem_erase.mp hk).1
  rw [hshift]
  have hlast_add : last + 1 = 0 := by
    ext
    rw [Fin.val_add, Fin.val_zero]
    rcases eq_or_ne N 1 with rfl | hN
    · simp
    · have h1 : 1 < N := Nat.lt_of_le_of_ne (NeZero.pos N) hN.symm
      rw [Fin.val_one', Nat.mod_eq_of_lt h1]
      change (N - 1 + 1) % N = 0
      rw [Nat.sub_add_cancel (NeZero.pos N), Nat.mod_self]
  have htot : ∑ k : Fin N, η (k + 1) = ∑ k : Fin N, η k :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin N)) η
  rw [← Finset.add_sum_erase univ (fun k ↦ η (k + 1)) (mem_univ last), hlast_add] at htot
  omega

private lemma sum_knopSahiComp_iter {N : ℕ} [NeZero N] (r : ℕ) (η : Fin N → ℕ) :
    ∑ k : Fin N, knopSahiComp^[r] η k = (∑ k : Fin N, η k) + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', sum_knopSahiComp, ih, Nat.add_assoc]

private lemma list_eq_filter_append_replicate_zero (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) :
    l = l.filter (fun x ↦ decide (0 < x)) ++ List.replicate (l.count 0) 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    by_cases ha : a = 0
    · subst ha
      have ht0 : ∀ b ∈ t, b = 0 := fun b hb ↦ Nat.eq_zero_of_le_zero (hl.1 b hb)
      have hfilt : t.filter (fun x ↦ decide (0 < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp [ht0 b hb]
      have htrep : t = List.replicate t.length 0 := List.eq_replicate_iff.mpr ⟨rfl, ht0⟩
      have hcnt : t.count 0 = t.length := by
        conv_lhs => rw [htrep]
        simp
      have hfilt0 : (0 :: t).filter (fun x ↦ decide (0 < x)) = [] := by
        rw [List.filter_cons_of_neg (by decide), hfilt]
      rw [hfilt0, List.nil_append, List.count_cons_self, hcnt, List.replicate_succ]
      exact congrArg (0 :: ·) htrep
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha
      have hcnt : (a :: t).count 0 = t.count 0 := by
        rw [List.count_cons, beq_eq_false_iff_ne.mpr ha]
        simp
      rw [List.filter_cons_of_pos (by simpa using hapos), hcnt, List.cons_append]
      exact congrArg (a :: ·) (ih hl.2)

private lemma exists_partition_partTuple_eq {N d : ℕ} {α : Fin N → ℕ}
    (hanti : Antitone α) (hsum : ∑ i : Fin N, α i = d) :
    ∃ lam : d.Partition, lam.parts.card ≤ N ∧ partTuple N lam = α := by
  let parts : Multiset ℕ := (univ.val.map α).filter (0 < ·)
  have hpos : ∀ x ∈ parts, 0 < x := fun x hx ↦ (Multiset.mem_filter.mp hx).2
  have hsum_parts : parts.sum = d := by
    have hsplit := Multiset.filter_add_not (fun x : ℕ ↦ 0 < x) (univ.val.map α)
    have hzero : ((univ.val.map α).filter (fun x : ℕ ↦ ¬ 0 < x)).sum = 0 :=
      Multiset.sum_eq_zero fun x hx ↦ by
        have := (Multiset.mem_filter.mp hx).2
        omega
    have hall : (univ.val.map α).sum = d := hsum
    have hsum_add := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, hzero, add_zero, hall] at hsum_add
    exact hsum_add
  let lam : d.Partition := ⟨parts, fun {x} hx ↦ hpos x hx, hsum_parts⟩
  have hcard : lam.parts.card ≤ N := by
    calc lam.parts.card ≤ (univ.val.map α).card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ = N := by simp
  refine ⟨lam, hcard, ?_⟩
  let l : List ℕ := List.ofFn α
  have hl_pair : l.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [l, List.length_ofFn] at hi hj
    simp only [l, List.getElem_ofFn]
    exact hanti (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  have hl_coe : (l : Multiset ℕ) = univ.val.map α := by
    have hfin : (List.finRange N : Multiset (Fin N)) = univ.val := rfl
    calc (List.ofFn α : Multiset ℕ) = ((List.finRange N).map α : Multiset ℕ) := by
          rw [List.ofFn_eq_map]
      _ = (List.finRange N : Multiset (Fin N)).map α := rfl
      _ = univ.val.map α := by rw [hfin]
  have hfilt_sort : l.filter (fun x ↦ decide (0 < x)) = lam.parts.sort (· ≥ ·) := by
    refine List.Perm.eq_of_pairwise' (hl_pair.filter _) (Multiset.pairwise_sort lam.parts (· ≥ ·))
      ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    change (l : Multiset ℕ).filter (fun x ↦ decide (0 < x) = true) = parts
    rw [hl_coe]
    exact Multiset.filter_congr fun x _ ↦ by simp
  have hdecomp := list_eq_filter_append_replicate_zero l hl_pair
  ext i
  rw [partTuple_def, ← hfilt_sort]
  have hi_l : l.getD i.1 0 = α i := by
    rw [List.getD_eq_getElem _ _ (by simp [l])]
    simp [l]
  rw [← hi_l]
  conv_rhs => rw [hdecomp]
  set p := l.filter (fun x ↦ decide (0 < x))
  by_cases hip : i.1 < p.length
  · rw [List.getD_eq_getElem _ _ hip,
      List.getD_eq_getElem _ _ (lt_of_lt_of_le hip (by simp)),
      List.getElem_append_left hip]
  · rw [List.getD_eq_default _ _ (not_lt.mp hip)]
    by_cases hilt : i.1 < (p ++ List.replicate (l.count 0) 0).length
    · rw [List.getD_eq_getElem _ _ hilt, List.getElem_append_right (not_lt.mp hip),
        List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (not_lt.mp hilt)]

private lemma sum_partTuple_eq_self (N : ℕ) {m : ℕ} (mu : m.Partition)
    (hcard : mu.parts.card ≤ N) :
    ∑ i : Fin N, partTuple N mu i = m := by
  have hlen : (mu.parts.sort (· ≥ ·)).length ≤ N := by
    rwa [Multiset.length_sort]
  have hsum_range : ∑ i ∈ range N, (mu.parts.sort (· ≥ ·)).getD i 0 =
      (mu.parts.sort (· ≥ ·)).sum := by
    have htake : ∀ k : ℕ, ∑ i ∈ range k, (mu.parts.sort (· ≥ ·)).getD i 0 =
        ((mu.parts.sort (· ≥ ·)).take k).sum := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hk : k < (mu.parts.sort (· ≥ ·)).length
        · rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
            List.sum_singleton, List.getD_eq_getElem _ _ hk]
        · have hkle : (mu.parts.sort (· ≥ ·)).length ≤ k := not_lt.mp hk
          rw [List.take_of_length_le hkle, List.take_of_length_le (Nat.le_succ_of_le hkle),
            List.getD_eq_default _ _ hkle, add_zero]
    rw [htake N, List.take_of_length_le hlen]
  calc ∑ i : Fin N, partTuple N mu i
      = ∑ i ∈ range N, (mu.parts.sort (· ≥ ·)).getD i 0 := by
        rw [← Fin.sum_univ_eq_sum_range]; rfl
    _ = (mu.parts.sort (· ≥ ·)).sum := hsum_range
    _ = m := mu.sum_sort_parts

/-- **Finite-alphabet 1-variable dual Jack Pieri positivity**: for $\theta > 0$, $r \le N$,
and $\mu \vdash m$ with $\ell(\mu) \le N$, the product $e_r(x_0, \dots, x_{N-1}) \cdot
P_\mu(x_0, \dots, x_{N-1}; \theta)$ is a nonnegative linear combination of the symmetric Jack
polynomials $P_\lambda(x_0, \dots, x_{N-1}; \theta)$ ($\lambda \vdash m + r$). -/
theorem exists_esymm_mul_jackPolyPart_eq_sum_nonneg {N : ℕ} [NeZero N] {θ : ℝ} (hθ : 0 < θ)
    {m r : ℕ} (hr : r ≤ N) {mu : m.Partition} (hmu : mu.parts.card ≤ N) :
    ∃ c : (m + r).Partition → ℝ, (∀ lam, 0 ≤ c lam) ∧
      esymm (Fin N) ℝ r * jackPolyPart N θ mu =
        ∑ lam : (m + r).Partition, c lam • jackPolyPart N θ lam := by
  classical
  let lam0 := partTuple N mu
  have hsym : (jackPoly N θ lam0).IsSymmetric := isSymmetric_jackPoly hθ lam0
  have hstep1 :
      symmetrizePoly N (((knopSahiPhi (R := ℝ) N) ^ r) (jackPoly N θ lam0)) =
        ((N.choose r : ℝ)⁻¹) • (esymm (Fin N) ℝ r * jackPoly N θ lam0) := by
    rw [knopSahiPhi_pow_of_isSymmetric hr hsym]
    exact symmetrizePoly_prod_X_mul_of_isSymmetric (card_filter_ge_sub N hr) hsym
  have hstep2 :
      symmetrizePoly N (((knopSahiPhi (R := ℝ) N) ^ r) (jackPoly N θ lam0)) =
        ∑ η ∈ compOrbit lam0,
          jackOrbitWeight θ η •
            symmetrizePoly N (nonsymmJack N θ (knopSahiComp^[r] η)) := by
    rw [jackPoly_def]
    have hsm : ∑ η ∈ compOrbit lam0, C (jackOrbitWeight θ η) * nonsymmJack N θ η =
        ∑ η ∈ compOrbit lam0, jackOrbitWeight θ η • nonsymmJack N θ η :=
      Finset.sum_congr rfl fun η _ ↦ (smul_eq_C_mul _ _).symm
    rw [hsm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [map_smul, map_smul, knopSahiPhi_pow_nonsymmJack hθ r η]
  have hterm : ∀ η ∈ compOrbit lam0,
      ∃ (a : ℝ) (lam : (m + r).Partition),
        0 ≤ a ∧ lam.parts.card ≤ N ∧
        jackOrbitWeight θ η • symmetrizePoly N (nonsymmJack N θ (knopSahiComp^[r] η)) =
          a • jackPolyPart N θ lam := fun η hη ↦ by
    obtain ⟨cη, hcη_pos, hcη_eq⟩ := symmetrizePoly_nonsymmJack hθ (knopSahiComp^[r] η)
    obtain ⟨σ, hσ⟩ := mem_compOrbit_iff.mp hη
    have hsum_η : ∑ i : Fin N, η i = m := by
      rw [← hσ]
      exact (Equiv.sum_comp σ lam0).trans (sum_partTuple_eq_self N mu hmu)
    have hsum_sort : ∑ i : Fin N, compSortDesc (knopSahiComp^[r] η) i = m + r := by
      change ∑ i : Fin N, (knopSahiComp^[r] η) (Tuple.sortDesc (knopSahiComp^[r] η) i) = m + r
      rw [Equiv.sum_comp (Tuple.sortDesc _) (knopSahiComp^[r] η), sum_knopSahiComp_iter, hsum_η]
    obtain ⟨lam, hlam_card, hlam_eq⟩ :=
      exists_partition_partTuple_eq (Tuple.antitone_sortDesc (knopSahiComp^[r] η)) hsum_sort
    change partTuple N lam = compSortDesc (knopSahiComp^[r] η) at hlam_eq
    refine ⟨jackOrbitWeight θ η * cη, lam,
      mul_nonneg (jackOrbitWeight_pos hθ η).le hcη_pos.le, hlam_card, ?_⟩
    rw [hcη_eq, smul_smul, ← hlam_eq, jackPolyPart_of_le θ hlam_card]
  choose a lam_of ha_nn hlam_card hterm_eq using hterm
  have hchoose_pos : (0 : ℝ) < (N.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  let coeff : (m + r).Partition → ℝ := fun ν ↦
    (N.choose r : ℝ) * ∑ η ∈ (compOrbit lam0).attach.filter (fun η ↦ lam_of η.1 η.2 = ν),
      a η.1 η.2
  refine ⟨coeff, fun ν ↦ mul_nonneg hchoose_pos.le
    (Finset.sum_nonneg fun η _ ↦ ha_nn η.1 η.2), ?_⟩
  rw [jackPolyPart_of_le θ hmu]
  have hmul : esymm (Fin N) ℝ r * jackPoly N θ lam0 =
      (N.choose r : ℝ) •
        symmetrizePoly N (((knopSahiPhi (R := ℝ) N) ^ r) (jackPoly N θ lam0)) := by
    rw [hstep1, smul_smul, mul_inv_cancel₀ hchoose_pos.ne', one_smul]
  rw [hmul, hstep2]
  have hrewrite :
      ∑ η ∈ compOrbit lam0,
        jackOrbitWeight θ η • symmetrizePoly N (nonsymmJack N θ (knopSahiComp^[r] η)) =
      ∑ η ∈ (compOrbit lam0).attach, a η.1 η.2 • jackPolyPart N θ (lam_of η.1 η.2) := by
    rw [← Finset.sum_attach (compOrbit lam0)]
    exact Finset.sum_congr rfl fun η _ ↦ hterm_eq η.1 η.2
  rw [hrewrite, Finset.smul_sum]
  have hgroup :
      ∑ η ∈ (compOrbit lam0).attach,
        (N.choose r : ℝ) • (a η.1 η.2 • jackPolyPart N θ (lam_of η.1 η.2)) =
      ∑ ν : (m + r).Partition,
        ∑ η ∈ (compOrbit lam0).attach.filter (fun η ↦ lam_of η.1 η.2 = ν),
          (N.choose r : ℝ) • (a η.1 η.2 • jackPolyPart N θ (lam_of η.1 η.2)) :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _).symm
  rw [hgroup]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hcongr :
      ∑ η ∈ (compOrbit lam0).attach.filter (fun η ↦ lam_of η.1 η.2 = ν),
        (N.choose r : ℝ) • (a η.1 η.2 • jackPolyPart N θ (lam_of η.1 η.2)) =
      ∑ η ∈ (compOrbit lam0).attach.filter (fun η ↦ lam_of η.1 η.2 = ν),
        ((N.choose r : ℝ) * a η.1 η.2) • jackPolyPart N θ ν :=
    Finset.sum_congr rfl fun η hη ↦ by rw [(mem_filter.mp hη).2, smul_smul]
  rw [hcongr, ← Finset.sum_smul, ← Finset.mul_sum]

/-- **Stable dual Jack Pieri positivity (basis coordinates)**: for $\theta > 0$, $\mu \vdash m$,
$r \in \mathbb{N}$, and $\lambda \vdash m + r$, the coefficient of $P_\lambda(\cdot; \theta)$ in
$P_\mu(\cdot; \theta) \cdot e_r$ is nonnegative. -/
theorem stableJackPBasis_repr_stableSymmetricMul_stableEsymm_nonneg {θ : ℝ} (hθ : 0 < θ)
    {m r : ℕ} (mu : m.Partition) (lam : (m + r).Partition) :
    0 ≤ (stableJackPBasis hθ (m + r)).repr
      (stableSymmetricMul ℝ m r (stableJackP hθ mu) (stableEsymm ℝ r)) lam := by
  let N := m + r + 1
  have hr : r ≤ N := by omega
  have hmu : mu.parts.card ≤ N := le_trans mu.card_parts_le (by omega)
  obtain ⟨c, hc_nn, heq⟩ := exists_esymm_mul_jackPolyPart_eq_sum_nonneg (N := N) hθ hr hmu
  have hstable :
      stableSymmetricMul ℝ m r (stableJackP hθ mu) (stableEsymm ℝ r) =
        ∑ ν : (m + r).Partition, c ν • stableJackP hθ ν := by
    apply (stableSymmetricProjSemiringEquiv ℝ (by omega : m + r ≤ N)).injective
    apply Subtype.ext
    rw [stableSymmetricProjSemiringEquiv_apply, stableSymmetricProjSemiringEquiv_apply,
      coe_stableSymmetricProj_stableSymmetricMul, coe_stableSymmetricProj_stableJackP,
      coe_stableSymmetricProj_stableEsymm, mul_comm, heq, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, Submodule.coe_smul, coe_stableSymmetricProj_stableJackP]
  have hsum_apply :
      ((stableJackPBasis hθ (m + r)).repr
        (∑ ν : (m + r).Partition, c ν • stableJackP hθ ν)) lam =
      ∑ ν : (m + r).Partition,
        ((stableJackPBasis hθ (m + r)).repr (c ν • stableJackP hθ ν)) lam := by
    rw [map_sum]
    exact map_sum (Finsupp.applyAddHom lam) _ _
  rw [hstable, hsum_apply]
  have hcoord : ∑ ν : (m + r).Partition,
      ((stableJackPBasis hθ (m + r)).repr (c ν • stableJackP hθ ν)) lam = c lam := by
    rw [Finset.sum_eq_single lam]
    · rw [map_smul, Finsupp.smul_apply, ← stableJackPBasis_apply hθ lam,
        Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · intro ν _ hν
      rw [map_smul, Finsupp.smul_apply, ← stableJackPBasis_apply hθ ν,
        Module.Basis.repr_self, Finsupp.single_eq_of_ne hν.symm, smul_eq_mul, mul_zero]
    · intro h; exact absurd (mem_univ lam) h
  rw [hcoord]
  exact hc_nn lam

/-- **Stable dual Jack Pieri positivity (inner product form)**: for $\theta > 0$, $\mu \vdash m$,
$r \in \mathbb{N}$, and $\lambda \vdash m + r$,
$$\langle Q_\lambda(\cdot; \theta), \, e_r \cdot P_\mu(\cdot; \theta) \rangle_\theta \ge 0.$$ -/
theorem SymmetricFunction.jackInner_stableJackQ_esymm_mul_stableJackP_nonneg
    {θ : ℝ} (hθ : 0 < θ) {m r : ℕ} (lam : (m + r).Partition) (mu : m.Partition) :
    0 ≤ PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
      ((DirectSum.of _ r (stableEsymm ℝ r) : SymmetricFunction ℝ) *
        SymmetricFunction.stableJackP hθ mu) := by
  have hmul :
      (DirectSum.of _ r (stableEsymm ℝ r) : SymmetricFunction ℝ) *
          SymmetricFunction.stableJackP hθ mu =
        DirectSum.of _ (m + r)
          (stableSymmetricMul ℝ m r (TauCeti.stableJackP hθ mu) (stableEsymm ℝ r)) :=
    SymmetricFunction.ext_specialization fun d ↦ by
      rw [map_mul, SymmetricFunction.specialization_of,
        SymmetricFunction.specialization_stableJackP, SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stableEsymm, coe_stableSymmetricProj_stableSymmetricMul,
        coe_stableSymmetricProj_stableJackP, coe_stableSymmetricProj_stableEsymm, mul_comm]
  rw [hmul, SymmetricFunction.stableJackQ_def, PaperLib.SymmetricFunction.jackInner_of_same,
    stableJackInner_comm, ← stableJackPBasis_repr_eq_stableJackInner]
  exact stableJackPBasis_repr_stableSymmetricMul_stableEsymm_nonneg hθ mu lam

end JackPieriPositivity

/-! ### 3. Elementary Column Jack Identity and Duality to Skew-Jack Positivity -/

section ColumnAndDuality

private lemma eq_ones_of_ones_dominates {r : ℕ} {ν : r.Partition}
    (hdom : (Nat.Partition.ones r).Dominates ν) :
    ν = Nat.Partition.ones r := by
  have htake1 := Nat.Partition.dominates_iff.mp hdom 1
  have hones_sort : (Nat.Partition.ones r).parts.sort (· ≥ ·) = List.replicate r 1 := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
      (List.pairwise_replicate.mpr (Or.inr le_rfl)) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Nat.Partition.ones_parts]
    rfl
  rw [hones_sort] at htake1
  have htake_le : ((List.replicate r 1).take 1).sum ≤ 1 := by
    cases r with
    | zero => simp
    | succ r' => simp
  have hall1 : ∀ x ∈ ν.parts, x = 1 := fun x hx ↦ by
    have hx_pos := ν.parts_pos hx
    cases hs : ν.parts.sort (· ≥ ·) with
    | nil =>
      have := (Multiset.mem_sort (· ≥ ·)).mpr hx
      simp [hs] at this
    | cons a tl =>
      have ha1 : a ≤ 1 := by
        rw [hs] at htake1
        simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil,
          add_zero] at htake1
        exact le_trans htake1 htake_le
      have hpair := Multiset.pairwise_sort ν.parts (· ≥ ·)
      rw [hs, List.pairwise_cons] at hpair
      have hx_mem : x ∈ a :: tl := hs ▸ (Multiset.mem_sort (· ≥ ·)).mpr hx
      rcases List.mem_cons.mp hx_mem with rfl | hxtl
      · omega
      · have := hpair.1 x hxtl
        omega
  have hcard : ν.parts.card = r := by
    have hsum := ν.parts_sum
    rw [Multiset.eq_replicate.mpr ⟨rfl, hall1⟩, Multiset.sum_replicate, smul_eq_mul,
      mul_one] at hsum
    exact hsum
  exact Nat.Partition.ext (by
    rw [Nat.Partition.ones_parts, Multiset.eq_replicate.mpr ⟨rfl, hall1⟩, hcard])

/-- For every $\theta > 0$ and $r \in \mathbb{N}$, the column Jack symmetric function
$P_{(1^r)}(\cdot; \theta)$ equals the elementary symmetric function $e_r$. -/
theorem stableJackP_ones {θ : ℝ} (hθ : 0 < θ) (r : ℕ) :
    stableJackP hθ (Nat.Partition.ones r) = stableEsymm ℝ r := by
  have hP_eq_m : stableJackP hθ (Nat.Partition.ones r) = stableMsymm ℝ (Nat.Partition.ones r) := by
    have hrepr := (stableMsymmBasis ℝ r).sum_repr (stableJackP hθ (Nat.Partition.ones r))
    rw [Finset.sum_eq_single (Nat.Partition.ones r)
      (fun ν _ hν ↦ by
        rw [stableMsymmBasis_repr_stableJackP_eq_zero_of_not_dominates hθ
          (fun hdom ↦ hν (eq_ones_of_ones_dominates hdom)), zero_smul])
      (fun h ↦ absurd (mem_univ _) h),
      stableMsymmBasis_repr_stableJackP_self, one_smul, stableMsymmBasis_apply] at hrepr
    exact hrepr.symm
  rw [hP_eq_m]
  refine stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [coe_stableSymmetricProj_stableMsymm, coe_stableSymmetricProj_stableEsymm,
    ← schurPoly_ones (σ := Fin d) (R := ℝ) r, schurPoly_eq_sum_kostkaNumber_smul_msymm]
  rw [Finset.sum_eq_single (Nat.Partition.ones r)
    (fun ν _ hν ↦ by
      rw [kostkaNumber_eq_zero_of_not_dominates (fun hdom ↦ hν (eq_ones_of_ones_dominates hdom)),
        Nat.cast_zero, zero_smul])
    (fun h ↦ absurd (mem_univ _) h),
    kostkaNumber_self, Nat.cast_one, one_smul]

/-- In `SymmetricFunction ℝ`, $P_{(1^r)}(\cdot; \theta) = e_r$ for every $\theta > 0$. -/
theorem SymmetricFunction.stableJackP_ones {θ : ℝ} (hθ : 0 < θ) (r : ℕ) :
    SymmetricFunction.stableJackP hθ (Nat.Partition.ones r) =
      DirectSum.of _ r (stableEsymm ℝ r) := by
  rw [SymmetricFunction.stableJackP_def, TauCeti.stableJackP_ones hθ r]

private lemma conjugate_indiscrete_eq_ones (r : ℕ) :
    (Nat.Partition.indiscrete r).conjugate = Nat.Partition.ones r := by
  refine YoungDiagram.ofPartition_injective (YoungDiagram.ext (Finset.ext fun ⟨i, j⟩ ↦ ?_))
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.ofPartition_conjugate,
    YoungDiagram.mem_transpose]
  change (j, i) ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete r) ↔
    (i, j) ∈ YoungDiagram.ofPartition (Nat.Partition.ones r)
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
    YoungDiagram.rowLen_ofPartition, YoungDiagram.rowLen_ofPartition]
  have hones_sort : (Nat.Partition.ones r).parts.sort (· ≥ ·) = List.replicate r 1 := by
    refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
      (List.pairwise_replicate.mpr (Or.inr le_rfl)) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Nat.Partition.ones_parts]
    rfl
  rw [hones_sort]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [Nat.Partition.indiscrete]
  · have hind_sort : (Nat.Partition.indiscrete r).parts.sort (· ≥ ·) = [r] := by
      refine List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _)
        (List.pairwise_singleton _ _) ?_
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, Nat.Partition.indiscrete_parts hr]
      rfl
    rw [hind_sort]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero]
      by_cases hi : i < r
      · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
        simp [hi]
      · rw [List.getD_eq_default _ _ (by simpa using not_lt.mp hi)]
        simp [hi]
    | succ j' =>
      simp only [List.getD_cons_succ, List.getD_nil, Nat.not_lt_zero, false_iff, not_lt]
      by_cases hi : i < r
      · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_replicate]
        omega
      · rw [List.getD_eq_default _ _ (by simpa using not_lt.mp hi)]
        omega

end ColumnAndDuality

/-! ### 4. Skew-Jack-Positivity and Jack-Positivity for All Thoma Specializations -/

namespace SymmetricFunction

open PaperLib.SymmetricFunction

section ThomaPositivity

private lemma stableJackQ_cast {θ : ℝ} (hθ : 0 < θ) {a b : ℕ} (h : a = b) (lam : a.Partition) :
    SymmetricFunction.stableJackQ hθ (h ▸ lam) = SymmetricFunction.stableJackQ hθ lam := by
  subst h
  rfl

/-- **1-variable skew-Jack positivity**: for $\theta > 0$ and all partitions $\lambda, \mu$,
$$Q_{\lambda/\mu}(\Alpha(1); \theta) \ge 0.$$ -/
theorem thomaSpec_pureAlpha_singleton_one_skewJackQ_nonneg {θ : ℝ} (hθ : 0 < θ)
    {n m : ℕ} (lam : n.Partition) (mu : m.Partition) :
    0 ≤ thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin 1 ↦ 1) fun _ ↦ zero_le_one)
      (SymmetricFunction.skewJackQ hθ lam mu) := by
  by_cases hmn : m ≤ n
  · rw [thomaSpec_pureAlpha_singleton_one_skewJackQ_eq hθ hmn lam mu,
      ← jackInner_omegaTheta hθ.ne', map_mul,
      omegaTheta_stableJackQ hθ lam, omegaTheta_stableJackP hθ mu,
      omegaTheta_stableJackQ hθ (Nat.Partition.indiscrete (n - m)),
      conjugate_indiscrete_eq_ones, stableJackP_ones (inv_pos.mpr hθ) (n - m),
      stableJackQ_eq_jackHookRatio_inv_smul_stableJackP (inv_pos.mpr hθ) mu.conjugate,
      Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
    have hlamP :
        SymmetricFunction.stableJackP (inv_pos.mpr hθ) lam.conjugate =
          jackHookRatio θ⁻¹ lam.conjugate •
            SymmetricFunction.stableJackQ (inv_pos.mpr hθ) lam.conjugate := by
      rw [stableJackQ_eq_jackHookRatio_inv_smul_stableJackP (inv_pos.mpr hθ) lam.conjugate,
        smul_smul, mul_inv_cancel₀ (jackHookRatio_pos (inv_pos.mpr hθ) lam.conjugate).ne',
        one_smul]
    rw [hlamP, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm
      (SymmetricFunction.stableJackP (inv_pos.mpr hθ) mu.conjugate)]
    refine mul_nonneg (inv_nonneg.mpr (jackHookRatio_pos (inv_pos.mpr hθ) mu.conjugate).le)
      (mul_nonneg (jackHookRatio_pos (inv_pos.mpr hθ) lam.conjugate).le ?_)
    have hnm : n = m + (n - m) := (Nat.add_sub_cancel' hmn).symm
    rw [← stableJackQ_cast (inv_pos.mpr hθ) hnm lam.conjugate]
    exact jackInner_stableJackQ_esymm_mul_stableJackP_nonneg (inv_pos.mpr hθ)
      (hnm ▸ lam.conjugate) mu.conjugate
  · rw [skewJackQ_eq_zero_of_lt hθ (lt_of_not_ge hmn), map_zero]

/-- Every 1-variable pure alpha specialization $\Alpha(c)$ ($c \ge 0$) is skew-Jack-positive
for $\theta > 0$. -/
theorem isSkewJackPositive_pureAlpha_singleton {θ c : ℝ} (hθ : 0 < θ) (hc : 0 ≤ c) :
    IsSkewJackPositive hθ
      (thomaSpec θ (ThomaCone.pureAlpha (fun _ : Fin 1 ↦ c) fun _ ↦ hc)) :=
  (isSkewJackPositive_iff hθ _).mpr fun lam mu ↦ by
    rw [thomaSpec_pureAlpha_singleton_skewJackQ hθ hc lam mu]
    exact mul_nonneg (pow_nonneg hc _)
      (thomaSpec_pureAlpha_singleton_one_skewJackQ_nonneg hθ lam mu)

private lemma thomaSpec_pureAlpha_zero_eq_counit (θ : ℝ) (a : Fin 0 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    thomaSpec θ (ThomaCone.pureAlpha a ha) = Bialgebra.counitAlgHom ℝ (SymmetricFunction ℝ) :=
  algHom_ext_psum.mpr fun k hk ↦ by
    rw [thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
      coe_stableSymmetricProj_stablePsum, psum, Finset.univ_eq_empty, Finset.sum_empty, map_zero,
      Bialgebra.counitAlgHom_apply, counit_of_ne_zero ℝ hk]

/-- **Pure alpha skew-Jack-positivity**: every finite pure alpha specialization $\Alpha(a)$
($a_i \ge 0$) is skew-Jack-positive for $\theta > 0$. -/
theorem isSkewJackPositive_pureAlpha {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    IsSkewJackPositive hθ (thomaSpec θ (ThomaCone.pureAlpha a ha)) := by
  induction m with
  | zero =>
    rw [thomaSpec_pureAlpha_zero_eq_counit θ a ha]
    exact isSkewJackPositive_counit hθ
  | succ m ih =>
    rw [thomaSpec_pureAlpha_succ_eq_specUnion θ a ha]
    exact isSkewJackPositive_specUnion
      (ih (fun i : Fin m ↦ a i.castSucc) (fun i ↦ ha i.castSucc))
      (isSkewJackPositive_pureAlpha_singleton hθ (ha (Fin.last m)))

/-- **Pure beta skew-Jack-positivity**: every finite pure beta specialization $\Beta(b)$
($b_i \ge 0$) is skew-Jack-positive for $\theta > 0$. -/
theorem isSkewJackPositive_pureBeta {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (b : Fin m → ℝ)
    (hb : ∀ i, 0 ≤ b i) :
    IsSkewJackPositive hθ (thomaSpec θ (ThomaCone.pureBeta b hb)) := by
  rw [thomaSpec_pureBeta hθ b hb]
  have hθ_indep :
      thomaSpec θ (ThomaCone.pureAlpha (fun i ↦ θ * b i) (fun i ↦ mul_nonneg hθ.le (hb i))) =
      thomaSpec θ⁻¹ (ThomaCone.pureAlpha (fun i ↦ θ * b i) (fun i ↦ mul_nonneg hθ.le (hb i))) := by
    rw [thomaSpec_pureAlpha, thomaSpec_pureAlpha]
  rw [hθ_indep]
  exact isSkewJackPositive_omegaTheta hθ
    (isSkewJackPositive_pureAlpha (inv_pos.mpr hθ) (fun i ↦ θ * b i)
      (fun i ↦ mul_nonneg hθ.le (hb i)))

private lemma tendsto_thomaSpec_uniform_pureAlpha_plancherel {θ δ : ℝ} (hδ : 0 ≤ δ)
    (x : SymmetricFunction ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦ thomaSpec θ
        (ThomaCone.pureAlpha (fun _ : Fin (m + 1) ↦ δ / ((m + 1 : ℕ) : ℝ))
          (fun _ ↦ div_nonneg hδ (Nat.cast_nonneg _))) x)
      Filter.atTop
      (nhds (thomaSpec θ (ThomaCone.plancherel δ hδ) x)) := by
  let ω : ℕ → ThomaCone := fun m ↦
    ThomaCone.pureAlpha (fun _ : Fin (m + 1) ↦ δ / ((m + 1 : ℕ) : ℝ))
      (fun _ ↦ div_nonneg hδ (Nat.cast_nonneg _))
  let ω0 : ThomaCone := ThomaCone.plancherel δ hδ
  have hpsum : ∀ r : ℕ, Filter.Tendsto (fun m : ℕ ↦
        thomaSpec θ (ω m) (DirectSum.of _ (r + 1) (stablePsum ℝ (Nat.succ_ne_zero r))))
      Filter.atTop
      (nhds (thomaSpec θ ω0
        (DirectSum.of _ (r + 1) (stablePsum ℝ (Nat.succ_ne_zero r))))) := fun r ↦ by
    cases r with
    | zero =>
      change Filter.Tendsto
        (fun m : ℕ ↦ thomaSpec θ (ω m) (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero)))
        Filter.atTop (nhds (thomaSpec θ ω0 (DirectSum.of _ 1 (stablePsum ℝ one_ne_zero))))
      rw [thomaSpec_plancherel θ hδ one_ne_zero, ite_eq_left rfl]
      refine tendsto_const_nhds.congr fun m ↦ Eq.symm ?_
      rw [thomaSpec_of_stablePsum_one, ThomaCone.pureAlpha_delta, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ δ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))]
    | succ r' =>
      change Filter.Tendsto (fun m : ℕ ↦ thomaSpec θ (ω m)
          (DirectSum.of _ (r' + 2) (stablePsum ℝ (Nat.succ_ne_zero (r' + 1))))) Filter.atTop
        (nhds (thomaSpec θ ω0
          (DirectSum.of _ (r' + 2) (stablePsum ℝ (Nat.succ_ne_zero (r' + 1))))))
      rw [thomaSpec_plancherel θ hδ (Nat.succ_ne_zero (r' + 1)), ite_eq_right (by omega)]
      have hinv : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
        Filter.Tendsto.inv_tendsto_atTop
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      have hlim0 : Filter.Tendsto
          (fun m : ℕ ↦ δ ^ (r' + 2) * (((m + 1 : ℕ) : ℝ)⁻¹) ^ (r' + 1))
          Filter.atTop (nhds 0) := by
        simpa [zero_pow (Nat.succ_ne_zero r'), mul_zero] using
          (hinv.pow (r' + 1)).const_mul (δ ^ (r' + 2))
      refine hlim0.congr fun m ↦ Eq.symm ?_
      rw [thomaSpec_pureAlpha, AlgHom.comp_apply, specialization_of,
        coe_stableSymmetricProj_stablePsum, psum, map_sum]
      simp only [map_pow, aeval_X, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, div_pow, inv_pow, pow_succ ((m + 1 : ℕ) : ℝ) (r' + 1)]
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)]
  obtain ⟨p, rfl⟩ := (psumAlgEquiv ℝ).surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [psumAlgEquiv_apply, psumAlgHom_def, aeval_C, AlgHom.commutes]
    exact tendsto_const_nhds
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p r ih =>
    simp only [map_mul, psumAlgEquiv_apply, psumAlgHom_X]
    exact ih.mul (hpsum r)

/-- **Plancherel skew-Jack-positivity**: every Plancherel specialization $\mathrm{Planch}(\delta)$
($\delta \ge 0$) is skew-Jack-positive for $\theta > 0$. -/
theorem isSkewJackPositive_plancherel {θ δ : ℝ} (hθ : 0 < θ) (hδ : 0 ≤ δ) :
    IsSkewJackPositive hθ (thomaSpec θ (ThomaCone.plancherel δ hδ)) :=
  isSkewJackPositive_of_tendsto hθ
    (fun x ↦ tendsto_thomaSpec_uniform_pureAlpha_plancherel hδ x)
    (fun m ↦ isSkewJackPositive_pureAlpha hθ
      (fun _ : Fin (m + 1) ↦ δ / ((m + 1 : ℕ) : ℝ))
      (fun _ ↦ div_nonneg hδ (Nat.cast_nonneg _)))

/-- **Kerov–Okounkov–Olshanski skew-Jack-positivity (`thm:KOO`)**: for every $\theta > 0$ and
every point $\omega \in \Omega$ of the Thoma cone, the specialization $\rho_\omega$ is
skew-Jack-positive. -/
theorem isSkewJackPositive_thomaSpec {θ : ℝ} (hθ : 0 < θ) (ω : ThomaCone) :
    IsSkewJackPositive hθ (thomaSpec θ ω) := by
  let δ' : ℝ := ω.delta - ∑' i, (ω.alpha i + ω.beta i)
  have hδ' : 0 ≤ δ' := sub_nonneg.mpr ω.tsum_add_le_delta
  exact isSkewJackPositive_of_tendsto hθ
    (fun x ↦ tendsto_thomaSpec_truncation hθ ω x)
    (fun K ↦ isSkewJackPositive_specUnion
      (isSkewJackPositive_pureAlpha hθ (fun i : Fin K ↦ ω.alpha i.1) fun i ↦ ω.alpha_nonneg i.1)
      (isSkewJackPositive_specUnion
        (isSkewJackPositive_pureBeta hθ (fun i : Fin K ↦ ω.beta i.1) fun i ↦ ω.beta_nonneg i.1)
        (isSkewJackPositive_plancherel hθ hδ')))

/-- **Kerov–Okounkov–Olshanski Jack-positivity (`thm:KOO`)**: for every $\theta > 0$ and every
point $\omega \in \Omega$ of the Thoma cone, the specialization $\rho_\omega$ is Jack-positive. -/
theorem isJackPositive_thomaSpec {θ : ℝ} (hθ : 0 < θ) (ω : ThomaCone) :
    IsJackPositive hθ (thomaSpec θ ω) :=
  (isSkewJackPositive_thomaSpec hθ ω).isJackPositive

/-- The union $(\rho_{\omega_1}, \rho_{\omega_2})$ of two Thoma specializations is
skew-Jack-positive for $\theta > 0$. -/
theorem isSkewJackPositive_specUnion_thomaSpec {θ : ℝ} (hθ : 0 < θ) (ω₁ ω₂ : ThomaCone) :
    IsSkewJackPositive hθ (specUnion (thomaSpec θ ω₁) (thomaSpec θ ω₂)) :=
  isSkewJackPositive_specUnion
    (isSkewJackPositive_thomaSpec hθ ω₁)
    (isSkewJackPositive_thomaSpec hθ ω₂)

/-- The union $(\rho_{\omega_1}, \rho_{\omega_2})$ of two Thoma specializations is
Jack-positive for $\theta > 0$. -/
theorem isJackPositive_specUnion_thomaSpec {θ : ℝ} (hθ : 0 < θ) (ω₁ ω₂ : ThomaCone) :
    IsJackPositive hθ (specUnion (thomaSpec θ ω₁) (thomaSpec θ ω₂)) :=
  (isSkewJackPositive_specUnion_thomaSpec hθ ω₁ ω₂).isJackPositive

/-- The $k$-fold union $k \rho_\omega$ of a Thoma specialization is skew-Jack-positive for
$\theta > 0$. -/
theorem isSkewJackPositive_specNSmul_thomaSpec {θ : ℝ} (hθ : 0 < θ) (k : ℕ) (ω : ThomaCone) :
    IsSkewJackPositive hθ (specNSmul k (thomaSpec θ ω)) :=
  isSkewJackPositive_specNSmul k (isSkewJackPositive_thomaSpec hθ ω)

/-- The $k$-fold union $k \rho_\omega$ of a Thoma specialization is Jack-positive for
$\theta > 0$. -/
theorem isJackPositive_specNSmul_thomaSpec {θ : ℝ} (hθ : 0 < θ) (k : ℕ) (ω : ThomaCone) :
    IsJackPositive hθ (specNSmul k (thomaSpec θ ω)) :=
  (isSkewJackPositive_specNSmul_thomaSpec hθ k ω).isJackPositive

/-- Nontrivial mixed Thoma witness: for every $\theta > 0$, there exists a Thoma point
$\omega \in \Omega$ with simultaneously positive alpha, beta, and Plancherel excess
$\delta - \sum_i (\alpha_i + \beta_i) > 0$ whose specialization is skew-Jack-positive and
Jack-positive. -/
theorem exists_mixed_thomaCone_isSkewJackPositive {θ : ℝ} (hθ : 0 < θ) :
    ∃ ω : ThomaCone,
      0 < ω.alpha 0 ∧ 0 < ω.beta 0 ∧ ∑' i, (ω.alpha i + ω.beta i) < ω.delta ∧
      IsSkewJackPositive hθ (thomaSpec θ ω) ∧ IsJackPositive hθ (thomaSpec θ ω) := by
  let a : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0
  have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; split_ifs <;> norm_num
  have ha_anti : Antitone a := fun i j hij ↦ by
    dsimp [a]
    split_ifs with hi hj hj
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
  have ha_sum : HasSum a 1 := by
    simpa [a] using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
  have hsum_add : ∑' i, (a i + a i) = 2 := by
    rw [ha_sum.summable.tsum_add ha_sum.summable, ha_sum.tsum_eq]
    norm_num
  let ω : ThomaCone :=
    { alpha := a
      beta := a
      alpha_nonneg := ha_nn
      beta_nonneg := ha_nn
      alpha_antitone := ha_anti
      beta_antitone := ha_anti
      delta := 3
      delta_nonneg := by norm_num
      summable_alpha := ha_sum.summable
      summable_beta := ha_sum.summable
      tsum_add_le_delta := by rw [hsum_add]; norm_num }
  refine ⟨ω, ?_, ?_, ?_, isSkewJackPositive_thomaSpec hθ ω, isJackPositive_thomaSpec hθ ω⟩
  · simp [ω, a]
  · simp [ω, a]
  · change ∑' i, (a i + a i) < 3
    rw [hsum_add]
    norm_num

end ThomaPositivity

end SymmetricFunction
end TauCeti
