module

public import PaperLib.RingTheory.Groebner.PommaretBasis.Basic

/-!
# Involutive Representations, Quotient and Colon by `X 0`, and Annihilator Basis

This module develops the involutive standard representation theorem for Pommaret bases,
the preservation of homogeneous Pommaret bases under setting `X 0 = 0` (`evalZeroAlgHom`)
for `ascDegRevLex`, the colon ideal by `X 0`, and the explicit `K`-basis and graded
dimensions of the `X 0`-annihilator submodule `annihilatorXZero`.

## Main declarations

- Involutive standard representations:
  `MonomialOrder.IsPommaretBasis.existsUnique_involutive_representation`,
  `MonomialOrder.IsPommaretBasis.isHomogeneous_involutive_coeff`.
- Evaluation at `X 0 = 0` and degree/class shifting:
  `MonomialOrder.evalZeroAlgHom_degree_mapDomain_succ`,
  `MonomialOrder.evalZeroAlgHom_degree_eq_comapDomain`,
  `MonomialOrder.evalZeroAlgHom_totalDegree_eq`,
  `MonomialOrder.evalZeroAlgHom_minClass_succ`,
  `MonomialOrder.IsPommaretBasis.evalZeroAlgHom_map`.
- Division and colon by `X 0`: `MonomialOrder.divXZero`, `MonomialOrder.X_zero_mul_divXZero`,
  `MonomialOrder.divXZero_ne_zero`, `MonomialOrder.degree_divXZero`,
  `MonomialOrder.isHomogeneous_divXZero`, `MonomialOrder.IsPommaretBasis.colon_X_zero`.
- Annihilator of `X 0`: `MonomialOrder.annihilatorXZero`,
  `MonomialOrder.mem_annihilatorXZero_iff`,
  `MonomialOrder.IsPommaretBasis.annihilatorXZeroBasis`,
  `MonomialOrder.IsPommaretBasis.annihilatorXZeroBasis_apply`,
  `MonomialOrder.IsPommaretBasis.finrank_annihilator_X_zero_homogeneous`.
-/

open MvPolynomial
open scoped MonomialOrder

namespace MonomialOrder

section AnnihilatorDef

/-- The `K`-submodule `{x : K[Fin (m + 1)] ⧸ I | X 0 • x = 0}` annihilated by `X 0` in the
quotient ring `K[Fin (m + 1)] ⧸ I`. -/
public def annihilatorXZero (K : Type*) [CommRing K] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin (m + 1)) K)) :
    Submodule K (MvPolynomial (Fin (m + 1)) K ⧸ I) where
  carrier := {x | Ideal.Quotient.mk I (X (0 : Fin (m + 1))) * x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change Ideal.Quotient.mk I (X 0) * (a + b) = 0
    rw [mul_add, ha, hb, add_zero]
  smul_mem' c x hx := by
    change Ideal.Quotient.mk I (X 0) * (c • x) = 0
    rw [mul_smul_comm, hx, smul_zero]

@[simp]
public lemma mem_annihilatorXZero_iff {K : Type*} [CommRing K] {m : ℕ}
    {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    {x : MvPolynomial (Fin (m + 1)) K ⧸ I} :
    x ∈ annihilatorXZero K I ↔ Ideal.Quotient.mk I (X (0 : Fin (m + 1))) * x = 0 := Iff.rfl

end AnnihilatorDef

public section

section InvolutiveAndXZero

variable {n m : ℕ} {K : Type*} [Field K]

/-- **Involutive standard representation.** If `H` is a Pommaret basis of `I` with respect to `mo`,
every `f ∈ I` admits a unique family `q : H → MvPolynomial (Fin n) K` such that
`f = ∑ h ∈ H.attach, q h * h.1` and every `q h` is supported on exponents involving only
multiplicative variables `i ≤ minClass (mo.degree h)`. -/
theorem IsPommaretBasis.existsUnique_involutive_representation
    {mo : MonomialOrder (Fin n)} {H : Finset (MvPolynomial (Fin n) K)}
    {I : Ideal (MvPolynomial (Fin n) K)} (hH : mo.IsPommaretBasis H I)
    {f : MvPolynomial (Fin n) K} (hf : f ∈ I) :
    ∃! q : H → MvPolynomial (Fin n) K,
      f = ∑ h ∈ H.attach, q h * h.1 ∧
      ∀ (h : H) (γ : Fin n →₀ ℕ), γ ∈ (q h).support →
        ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin n),
          i ∈ γ.support → i ≤ Finsupp.minClass _ hne := by
  classical
  have huniq : ∀ q : H → MvPolynomial (Fin n) K,
      (∀ (h : H) (γ : Fin n →₀ ℕ), γ ∈ (q h).support →
        ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin n),
          i ∈ γ.support → i ≤ Finsupp.minClass _ hne) →
      (∑ h ∈ H.attach, q h * h.1 = 0) → ∀ h : H, q h = 0 := by
    intro q hsupp hsum
    by_contra hne_all; push Not at hne_all
    let S := H.attach.filter (fun h : H ↦ q h ≠ 0)
    have hSne : S.Nonempty :=
      let ⟨h, hh⟩ := hne_all; ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_attach _ h, hh⟩⟩
    obtain ⟨h₀, hh₀S, hmax⟩ := Finset.exists_max_image S
      (fun h : H ↦ mo.toSyn (mo.degree (q h * h.1))) hSne
    have hh₀q : q h₀ ≠ 0 := (Finset.mem_filter.mp hh₀S).2
    have hh₀0 : h₀.1 ≠ 0 := (hH.1 h₀.1 h₀.2).2
    set δ := mo.degree (q h₀ * h₀.1)
    have hδ_dvd : (mo.degree h₀.1).PommaretDvd δ :=
      Finsupp.pommaretDvd_iff_exists_add.mpr ⟨mo.degree (q h₀),
        by dsimp only [δ]; rw [mo.degree_mul hh₀q hh₀0, add_comm],
        fun hne i hi ↦ hsupp h₀ _ (mo.degree_mem_support hh₀q) hne i hi⟩
    have hlt_other : ∀ h ∈ S, h ≠ h₀ → mo.toSyn (mo.degree (q h * h.1)) < mo.toSyn δ := by
      intro h hhS hne
      refine lt_of_le_of_ne (hmax h hhS) fun heq ↦ hne ?_
      have hhq := (Finset.mem_filter.mp hhS).2
      have hh0 := (hH.1 h.1 h.2).2
      have hhdvd : (mo.degree h.1).PommaretDvd δ :=
        Finsupp.pommaretDvd_iff_exists_add.mpr ⟨mo.degree (q h),
          by rw [← mo.toSyn.injective heq, mo.degree_mul hhq hh0, add_comm],
          fun hne' i hi ↦ hsupp h _ (mo.degree_mem_support hhq) hne' i hi⟩
      have hδU : δ ∈ (monomialUpperSet (mo.initialIdeal I) : Set (Fin n →₀ ℕ)) :=
        (monomialUpperSet (mo.initialIdeal I)).upper hδ_dvd.le
          (monomial_degree_mem_initialIdeal (hH.1 h₀.1 h₀.2).1 hh₀0)
      exact Subtype.ext (hH.2.1 h.2 h₀.2 ((hH.2.2.2 δ hδU).unique
        ⟨Finset.mem_image_of_mem _ h.2, hhdvd⟩ ⟨Finset.mem_image_of_mem _ h₀.2, hδ_dvd⟩))
    have hcoeff0 : (∑ h ∈ H.attach, q h * h.1).coeff δ = 0 := by rw [hsum]; simp
    rw [coeff_sum] at hcoeff0
    have hsum_eq : ∑ h ∈ H.attach, (q h * h.1).coeff δ = (q h₀ * h₀.1).coeff δ := by
      refine Finset.sum_eq_single h₀ (fun h _ hne ↦ ?_)
        (fun hnot ↦ absurd (Finset.mem_attach _ h₀) hnot)
      by_cases hq0 : q h = 0
      · simp [hq0]
      · exact notMem_support_iff.mp fun hmem ↦
          not_lt_of_ge (mo.le_degree hmem)
            (hlt_other h (Finset.mem_filter.mpr ⟨Finset.mem_attach _ h, hq0⟩) hne)
    rw [hsum_eq] at hcoeff0
    exact (mo.leadingCoeff_ne_zero_iff.mpr (mul_ne_zero hh₀q hh₀0)) hcoeff0
  have hex : ∀ s : mo.syn, ∀ g : MvPolynomial (Fin n) K, g ∈ I →
      (g ≠ 0 → mo.toSyn (mo.degree g) ≤ s) →
      ∃ q : H → MvPolynomial (Fin n) K,
        g = ∑ h ∈ H.attach, q h * h.1 ∧
        ∀ (h : H) (γ : Fin n →₀ ℕ), γ ∈ (q h).support →
          ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin n),
            i ∈ γ.support → i ≤ Finsupp.minClass _ hne := by
    intro s; induction s using WellFoundedLT.induction with
    | ind s ih =>
      intro g hgI hgs
      by_cases hg0 : g = 0
      · exact ⟨fun _ ↦ 0, by simp [hg0], fun _ _ hγ ↦ by simp at hγ⟩
      obtain ⟨α, ⟨hαimg, hαdvd⟩, _⟩ := hH.2.2.2 _ (monomial_degree_mem_initialIdeal hgI hg0)
      obtain ⟨h₀, hh₀H, rfl⟩ := Finset.mem_image.mp hαimg
      have hh₀0 := (hH.1 h₀ hh₀H).2
      obtain ⟨γ, hγeq, hγsupp⟩ := Finsupp.pommaretDvd_iff_exists_add.mp hαdvd
      set c : K := mo.leadingCoeff g / mo.leadingCoeff h₀
      set term : MvPolynomial (Fin n) K := monomial γ c
      have hc0 : c ≠ 0 :=
        div_ne_zero (mo.leadingCoeff_ne_zero_iff.mpr hg0) (mo.leadingCoeff_ne_zero_iff.mpr hh₀0)
      have hterm0 : term ≠ 0 := by simp [term, hc0]
      set g₁ := g - term * h₀
      have hg₁I : g₁ ∈ I := I.sub_mem hgI (I.mul_mem_left _ (hH.1 h₀ hh₀H).1)
      have hterm_deg : mo.degree (term * h₀) = mo.degree g := by
        rw [mo.degree_mul hterm0 hh₀0, mo.degree_monomial, ite_eq_right hc0, add_comm, ← hγeq]
      have hterm_lc : (term * h₀).coeff (mo.degree g) = mo.leadingCoeff g := by
        rw [← hterm_deg]; change mo.leadingCoeff (term * h₀) = mo.leadingCoeff g
        rw [mo.leadingCoeff_mul, mo.leadingCoeff_monomial]
        exact div_mul_cancel₀ _ (mo.leadingCoeff_ne_zero_iff.mpr hh₀0)
      let fterm : H → MvPolynomial (Fin n) K := fun h ↦ if h = ⟨h₀, hh₀H⟩ then term else 0
      have hfterm_sum : ∑ h ∈ H.attach, fterm h * h.1 = term * h₀ := by
        rw [Finset.sum_eq_single ⟨h₀, hh₀H⟩ (fun h _ hne ↦ by simp [fterm, hne])
          (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
        simp [fterm]
      have hfterm_supp : ∀ (h : H) (δ : Fin n →₀ ℕ), δ ∈ (fterm h).support →
          ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin n),
            i ∈ δ.support → i ≤ Finsupp.minClass _ hne := by
        intro h δ hδ hne i hi
        by_cases heq : h = ⟨h₀, hh₀H⟩
        · subst heq; simp only [fterm, ↓reduceIte] at hδ
          exact hγsupp hne i ((Finset.mem_singleton.mp (support_monomial_subset hδ)) ▸ hi)
        · simp [fterm, heq] at hδ
      by_cases hg₁0 : g₁ = 0
      · exact ⟨fterm, by rw [hfterm_sum]; exact sub_eq_zero.mp hg₁0, hfterm_supp⟩
      · have hlt : mo.toSyn (mo.degree g₁) < s :=
          lt_of_lt_of_le (mo.degree_sub_lt hg₁0 (by rw [hterm_deg]) hterm_lc) (hgs hg0)
        obtain ⟨q₁, hq₁sum, hq₁supp⟩ := ih _ hlt g₁ hg₁I (fun _ ↦ le_rfl)
        refine ⟨fun h ↦ q₁ h + fterm h, ?_, fun h δ hδ hne i hi ↦ ?_⟩
        · simp_rw [add_mul, Finset.sum_add_distrib, ← hq₁sum, hfterm_sum]; simp [g₁]
        · rcases Finset.mem_union.mp (support_add hδ) with h1 | h2
          · exact hq₁supp h δ h1 hne i hi
          · exact hfterm_supp h δ h2 hne i hi
  obtain ⟨q, hqsum, hqsupp⟩ := hex (mo.toSyn (mo.degree f)) f hf (fun _ ↦ le_rfl)
  refine ⟨q, ⟨hqsum, hqsupp⟩, fun q' ⟨hq'sum, hq'supp⟩ ↦ funext fun h ↦ sub_eq_zero.mp ?_⟩
  refine huniq (fun x ↦ q' x - q x) (fun x γ hγ hne i hi ↦ ?_) (by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← hq'sum, ← hqsum, sub_self]) h
  rcases Finset.mem_union.mp (support_sub _ _ _ hγ) with h1 | h2
  · exact hq'supp x γ h1 hne i hi
  · exact hqsupp x γ h2 hne i hi

/-- In an involutive standard representation of a homogeneous polynomial `f` of degree `d` with
respect to a homogeneous Pommaret basis `H`, every coefficient polynomial `q h` is homogeneous of
degree `d - (mo.degree h).degree` (and vanishes if `d < (mo.degree h).degree`). -/
theorem IsPommaretBasis.isHomogeneous_involutive_coeff
    {mo : MonomialOrder (Fin n)} {H : Finset (MvPolynomial (Fin n) K)}
    {I : Ideal (MvPolynomial (Fin n) K)} (hH : mo.IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous (mo.degree h).degree)
    {d : ℕ} {f : MvPolynomial (Fin n) K} (hf : f ∈ I) (hf_hom : f.IsHomogeneous d)
    {q : H → MvPolynomial (Fin n) K}
    (hq_sum : f = ∑ h ∈ H.attach, q h * h.1)
    (hq_supp : ∀ (h : H) (γ : Fin n →₀ ℕ), γ ∈ (q h).support →
      ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin n), i ∈ γ.support → i ≤ Finsupp.minClass _ hne) :
    ∀ h : H, (d < (mo.degree h.1).degree → q h = 0) ∧
      ((mo.degree h.1).degree ≤ d → (q h).IsHomogeneous (d - (mo.degree h.1).degree)) := by
  classical
  let q' : H → MvPolynomial (Fin n) K := fun h ↦
    if (mo.degree h.1).degree ≤ d then homogeneousComponent (d - (mo.degree h.1).degree) (q h)
    else 0
  have hq'_sum : f = ∑ h ∈ H.attach, q' h * h.1 := by
    conv_lhs => rw [← homogeneousComponent_eq_self hf_hom, hq_sum, map_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    ext α; rw [coeff_homogeneousComponent]
    by_cases hle : (mo.degree h.1).degree ≤ d
    · simp only [q', ite_eq_left hle, coeff_mul]
      split_ifs with hαd
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [coeff_homogeneousComponent]
        by_cases h2 : (h.1).coeff p.2 = 0
        · simp [h2]
        · have hp2 : p.2.degree = (mo.degree h.1).degree := by
            rw [DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin n)) p.2]
            exact hH_hom h.1 h.2 h2
          have hp1 : p.1.degree = d - (mo.degree h.1).degree := by
            have := congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
            rw [map_add, hp2] at this; omega
          rw [ite_eq_left hp1]
      · refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
        by_cases h2 : (h.1).coeff p.2 = 0
        · simp [h2]
        · rw [coeff_homogeneousComponent]
          split_ifs with hp1
          · exfalso; apply hαd
            have hp2 : p.2.degree = (mo.degree h.1).degree := by
              rw [DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin n)) p.2]
              exact hH_hom h.1 h.2 h2
            have := congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
            rw [map_add, hp1, hp2] at this; omega
          · simp
    · simp only [q', ite_eq_right hle, zero_mul, AddMonoidAlgebra.coeff_zero]
      split_ifs with hαd
      · rw [coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        by_cases h2 : (h.1).coeff p.2 = 0
        · simp [h2]
        · exfalso
          have hp2 : p.2.degree = (mo.degree h.1).degree := by
            rw [DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin n)) p.2]
            exact hH_hom h.1 h.2 h2
          have := congr_arg Finsupp.degree (Finset.mem_antidiagonal.mp hp)
          rw [map_add, hp2] at this; omega
      · rfl
  have hq'_supp : ∀ (h : H) (γ : Fin n →₀ ℕ), γ ∈ (q' h).support →
      ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin n), i ∈ γ.support → i ≤ Finsupp.minClass _ hne := by
    intro h γ hγ hne i hi
    by_cases hle : (mo.degree h.1).degree ≤ d
    · simp only [q', ite_eq_left hle, mem_support_iff, coeff_homogeneousComponent] at hγ
      exact hq_supp h γ (mem_support_iff.mpr fun h0 ↦ by simp [h0] at hγ) hne i hi
    · simp [q', ite_eq_right hle] at hγ
  have heq : q = q' :=
    (hH.existsUnique_involutive_representation hf).unique ⟨hq_sum, hq_supp⟩ ⟨hq'_sum, hq'_supp⟩
  intro h; rw [heq]
  exact ⟨fun hlt ↦ by simp [q', not_le.mpr hlt],
    fun hle ↦ by simp only [q', ite_eq_left hle]; exact homogeneousComponent_isHomogeneous _ _⟩

private lemma degree_mapDomain_succ (γ : Fin m →₀ ℕ) :
    (γ.mapDomain Fin.succ).degree = γ.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ,
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi),
    zero_add]
  exact Finset.sum_congr rfl fun i _ ↦
    Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m) γ i

private lemma ascDegRevLex_succ_lt_iff {α β : Fin m →₀ ℕ} :
    (ascDegRevLex m).toSyn α < (ascDegRevLex m).toSyn β ↔
      (ascDegRevLex (m + 1)).toSyn (α.mapDomain Fin.succ) <
        (ascDegRevLex (m + 1)).toSyn (β.mapDomain Fin.succ) := by
  rw [ascDegRevLex_lt_iff_exists, ascDegRevLex_lt_iff_exists, degree_mapDomain_succ,
    degree_mapDomain_succ]
  have hzero : ∀ γ : Fin m →₀ ℕ, (γ.mapDomain Fin.succ) 0 = 0 := fun γ ↦
    Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨i, hi, hlt⟩
    refine ⟨i.succ, fun j hj ↦ ?_, by
      simpa [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)] using hlt⟩
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · rw [hzero, hzero]
    · simpa [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)] using
        hi k (Fin.succ_lt_succ_iff.mp hj)
  · rintro ⟨i, hi, hlt⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
    · rw [hzero, hzero] at hlt; exact absurd hlt (lt_irrefl _)
    · refine ⟨k, fun j hj ↦ ?_, ?_⟩
      · simpa [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)] using
          hi j.succ (Fin.succ_lt_succ_iff.mpr hj)
      · simpa [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)] using hlt

private lemma ascDegRevLex_succ_le_iff {α β : Fin m →₀ ℕ} :
    α ≼[ascDegRevLex m] β ↔
      α.mapDomain Fin.succ ≼[ascDegRevLex (m + 1)] β.mapDomain Fin.succ := by
  rw [le_iff_eq_or_lt, le_iff_eq_or_lt, (ascDegRevLex m).toSyn.injective.eq_iff,
    (ascDegRevLex (m + 1)).toSyn.injective.eq_iff,
    (Finsupp.mapDomain_injective (Fin.succ_injective m)).eq_iff.symm, ascDegRevLex_succ_lt_iff]

private lemma minClass_mapDomain_succ {α : Fin m →₀ ℕ} (hα : α ≠ 0)
    (hαs : α.mapDomain Fin.succ ≠ 0) :
    Finsupp.minClass (α.mapDomain Fin.succ) hαs = (Finsupp.minClass α hα).succ := by
  refine (Finsupp.minClass_eq_iff hαs).mpr ⟨?_, fun j hj ↦ ?_⟩
  · rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)]
    exact Finsupp.apply_minClass_ne_zero α hα
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)
    · rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)]
      exact Finsupp.apply_eq_zero_of_lt_minClass hα (Fin.succ_lt_succ_iff.mp hj)

/-- If `h ≠ 0` in `K[Fin (m + 1)]` has `0`-th leading exponent equal to `0` under
`ascDegRevLex (m + 1)`, then `evalZeroAlgHom K m h ≠ 0` and its leading exponent pushes forward
along `Fin.succ` to the leading exponent of `h`. -/
theorem evalZeroAlgHom_degree_mapDomain_succ {h : MvPolynomial (Fin (m + 1)) K} (hh0 : h ≠ 0)
    (hdeg0 : (ascDegRevLex (m + 1)).degree h 0 = 0) :
    evalZeroAlgHom K m h ≠ 0 ∧
      ((ascDegRevLex m).degree (evalZeroAlgHom K m h)).mapDomain Fin.succ =
        (ascDegRevLex (m + 1)).degree h := by
  set α := (ascDegRevLex (m + 1)).degree h
  have hαsub : (α.support : Set (Fin (m + 1))) ⊆ Set.range Fin.succ := fun i hi ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact absurd hdeg0 (Finsupp.mem_support_iff.mp hi)
    · exact ⟨j, rfl⟩
  set α' := α.comapDomain Fin.succ (Fin.succ_injective m).injOn
  have hα'map : α'.mapDomain Fin.succ = α :=
    α.mapDomain_comapDomain Fin.succ (Fin.succ_injective m) hαsub
  have hα'supp : α' ∈ (evalZeroAlgHom K m h).support := by
    rw [mem_support_iff, coeff_evalZeroAlgHom, hα'map]
    exact (ascDegRevLex (m + 1)).leadingCoeff_ne_zero_iff.mpr hh0
  have hev0 : evalZeroAlgHom K m h ≠ 0 := fun h0 ↦ by simp [h0] at hα'supp
  have hdeg_eq : (ascDegRevLex m).degree (evalZeroAlgHom K m h) = α' :=
    (ascDegRevLex m).toSyn.injective <| le_antisymm
      ((ascDegRevLex m).degree_le_iff.mpr fun β hβ ↦ by
        rw [mem_support_iff, coeff_evalZeroAlgHom] at hβ
        exact ascDegRevLex_succ_le_iff.mpr
          (hα'map.symm ▸ (ascDegRevLex (m + 1)).le_degree (mem_support_iff.mpr hβ)))
      ((ascDegRevLex m).le_degree hα'supp)
  exact ⟨hev0, hdeg_eq.symm ▸ hα'map⟩

/-- Explicit `comapDomain` formula for `(ascDegRevLex m).degree (evalZeroAlgHom K m h)` when
`(ascDegRevLex (m + 1)).degree h 0 = 0`. -/
theorem evalZeroAlgHom_degree_eq_comapDomain {h : MvPolynomial (Fin (m + 1)) K} (hh0 : h ≠ 0)
    (hdeg0 : (ascDegRevLex (m + 1)).degree h 0 = 0) :
    (ascDegRevLex m).degree (evalZeroAlgHom K m h) =
      ((ascDegRevLex (m + 1)).degree h).comapDomain Fin.succ (Fin.succ_injective m).injOn := by
  have hmap := (evalZeroAlgHom_degree_mapDomain_succ hh0 hdeg0).2
  ext i
  rw [Finsupp.comapDomain_apply, ← hmap,
    Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)]

/-- Evaluating at `X 0 = 0` preserves `totalDegree` whenever the `ascDegRevLex` leading exponent
has `0`-th coordinate `0`. -/
theorem evalZeroAlgHom_totalDegree_eq {h : MvPolynomial (Fin (m + 1)) K} (hh0 : h ≠ 0)
    (hdeg0 : (ascDegRevLex (m + 1)).degree h 0 = 0) :
    (evalZeroAlgHom K m h).totalDegree = h.totalDegree := by
  rw [(isDegreeCompatible_ascDegRevLex m).totalDegree_eq_degree,
    (isDegreeCompatible_ascDegRevLex (m + 1)).totalDegree_eq_degree,
    ← (evalZeroAlgHom_degree_mapDomain_succ hh0 hdeg0).2, degree_mapDomain_succ]

/-- For any nonzero `h : K[Fin (m + 1)]` whose `ascDegRevLex` leading exponent has positive
`minClass`, evaluating at `X 0 = 0` yields a nonzero polynomial of the same `totalDegree`, whose
leading exponent shifts down by `Fin.succ` and whose `minClass` decreases by `1`. -/
theorem evalZeroAlgHom_minClass_succ {h : MvPolynomial (Fin (m + 1)) K} (hh0 : h ≠ 0)
    (hne : (ascDegRevLex (m + 1)).degree h ≠ 0)
    (hpos : 0 < Finsupp.minClass ((ascDegRevLex (m + 1)).degree h) hne) :
    evalZeroAlgHom K m h ≠ 0 ∧
      ∃ hne' : (ascDegRevLex m).degree (evalZeroAlgHom K m h) ≠ 0,
        (Finsupp.minClass ((ascDegRevLex m).degree (evalZeroAlgHom K m h)) hne').succ =
          Finsupp.minClass ((ascDegRevLex (m + 1)).degree h) hne ∧
        (evalZeroAlgHom K m h).totalDegree = h.totalDegree ∧
        ((ascDegRevLex m).degree (evalZeroAlgHom K m h)).mapDomain Fin.succ =
          (ascDegRevLex (m + 1)).degree h := by
  have hdeg0 : (ascDegRevLex (m + 1)).degree h 0 = 0 :=
    Finsupp.apply_eq_zero_of_lt_minClass hne hpos
  obtain ⟨hev0, hmap⟩ := evalZeroAlgHom_degree_mapDomain_succ hh0 hdeg0
  have hne' : (ascDegRevLex m).degree (evalZeroAlgHom K m h) ≠ 0 := fun h0 ↦
    hne (by rw [← hmap, h0, Finsupp.mapDomain_zero])
  have hmin : (Finsupp.minClass ((ascDegRevLex m).degree (evalZeroAlgHom K m h)) hne').succ =
      Finsupp.minClass ((ascDegRevLex (m + 1)).degree h) hne := by
    have h1 := minClass_mapDomain_succ hne' (hmap.symm ▸ hne)
    simpa [hmap] using h1.symm
  exact ⟨hev0, hne', hmin, evalZeroAlgHom_totalDegree_eq hh0 hdeg0, hmap⟩

/-- **Quotient by `X 0` preserves Pommaret bases (for `ascDegRevLex`).** Let `I` be a homogeneous
ideal of `K[Fin (m + 1)]` with homogeneous Pommaret basis `H` w.r.t. `ascDegRevLex (m + 1)`.
Then evaluating at `X 0 = 0` maps `H_{>0} = {h ∈ H | ∀ hne, 0 < minClass (deg h)}` bijectively
onto a homogeneous Pommaret basis of `I.map (evalZeroAlgHom K m)` w.r.t. `ascDegRevLex m`. -/
theorem IsPommaretBasis.evalZeroAlgHom_map [DecidableEq (MvPolynomial (Fin m) K)]
    {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hH : (ascDegRevLex (m + 1)).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex (m + 1)).degree h).degree) :
    let Hpos := H.filter (fun h ↦ ∀ hne : (ascDegRevLex (m + 1)).degree h ≠ 0,
      0 < Finsupp.minClass _ hne)
    Set.InjOn (evalZeroAlgHom K m) (Hpos : Set _) ∧
      (ascDegRevLex m).IsPommaretBasis (Hpos.image (evalZeroAlgHom K m))
        (I.map (evalZeroAlgHom K m).toRingHom) ∧
      ∀ g ∈ Hpos.image (evalZeroAlgHom K m),
        g.IsHomogeneous ((ascDegRevLex m).degree g).degree := by
  classical
  intro Hpos
  have heval_deg : ∀ h ∈ Hpos, evalZeroAlgHom K m h ≠ 0 ∧
      ((ascDegRevLex m).degree (evalZeroAlgHom K m h)).mapDomain Fin.succ =
        (ascDegRevLex (m + 1)).degree h := fun h hh ↦
    evalZeroAlgHom_degree_mapDomain_succ (hH.1 h (Finset.mem_filter.mp hh).1).2 (by
      by_cases h0 : (ascDegRevLex (m + 1)).degree h = 0
      · simp [h0]
      · exact Finsupp.apply_eq_zero_of_lt_minClass h0 ((Finset.mem_filter.mp hh).2 h0))
  have hzero_kill : ∀ h ∈ H, h ∉ Hpos → evalZeroAlgHom K m h = 0 := fun h hhH hnot ↦ by
    have hpos0 : 0 < (ascDegRevLex (m + 1)).degree h 0 := by
      by_contra h0; apply hnot
      refine Finset.mem_filter.mpr ⟨hhH, fun hne ↦ Fin.pos_iff_ne_zero.mpr fun hmin0 ↦ ?_⟩
      have := Finsupp.apply_minClass_pos ((ascDegRevLex (m + 1)).degree h) hne
      rw [hmin0] at this; omega
    obtain ⟨_, q, hq⟩ := X_zero_dvd_of_ascDegRevLex_degree_pos (hH_hom h hhH) (hH.1 h hhH).2 hpos0
    rw [hq, map_mul, evalZeroAlgHom_X_zero, zero_mul]
  have hinj : Set.InjOn (evalZeroAlgHom K m) (Hpos : Set _) := fun h₁ hh₁ h₂ hh₂ heq ↦ by
    have h1 := (heval_deg h₁ hh₁).2; rw [heq] at h1
    exact hH.2.1 (Finset.mem_filter.mp hh₁).1 (Finset.mem_filter.mp hh₂).1
      (h1.symm.trans (heval_deg h₂ hh₂).2)
  have hinj_deg : Set.InjOn (ascDegRevLex m).degree
      ((Hpos.image (evalZeroAlgHom K m) : Finset (MvPolynomial (Fin m) K)) :
        Set (MvPolynomial (Fin m) K)) := by
    intro g₁ hg₁ g₂ hg₂ hdeg
    obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₁)
    obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hg₂)
    have h1 := (heval_deg h₁ hh₁).2; rw [hdeg] at h1
    rw [hH.2.1 (Finset.mem_filter.mp hh₁).1 (Finset.mem_filter.mp hh₂).1
      (h1.symm.trans (heval_deg h₂ hh₂).2)]
  have hmem_in : ∀ β : Fin m →₀ ℕ,
      β ∈ monomialUpperSet ((ascDegRevLex m).initialIdeal
        (I.map (evalZeroAlgHom K m).toRingHom)) ↔
        β.mapDomain Fin.succ ∈ monomialUpperSet ((ascDegRevLex (m + 1)).initialIdeal I) := by
    intro β; constructor
    · intro hβ
      obtain ⟨p, hpI, hp0, hpβ⟩ := monomial_mem_initialIdeal_iff.mp hβ
      obtain ⟨f, hfI, rfl⟩ :=
        (Ideal.mem_map_iff_of_surjective _ (evalZeroAlgHom_surjective K m)).mp hpI
      obtain ⟨q, ⟨hqsum, hqsupp⟩, _⟩ := hH.existsUnique_involutive_representation hfI
      have hpeq : evalZeroAlgHom K m f =
          ∑ h ∈ H.attach, evalZeroAlgHom K m (q h) * evalZeroAlgHom K m h.1 := by
        conv_lhs => rw [hqsum, map_sum]
        exact Finset.sum_congr rfl fun h _ ↦ map_mul _ _ _
      let T := H.attach.filter (fun h : H ↦ evalZeroAlgHom K m (q h) ≠ 0 ∧ h.1 ∈ Hpos)
      have hTne : T.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        apply hp0; rw [hpeq]
        refine Finset.sum_eq_zero fun h _ ↦ ?_
        by_cases hhpos : h.1 ∈ Hpos
        · by_cases hq0 : evalZeroAlgHom K m (q h) = 0
          · simp [hq0]
          · have hmemT : h ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_attach _ h, hq0, hhpos⟩
            rw [hemp] at hmemT; exact absurd hmemT (Finset.notMem_empty _)
        · rw [hzero_kill h.1 h.2 hhpos, mul_zero]
      obtain ⟨h₀, hh₀T, hmax⟩ := Finset.exists_max_image T
        (fun h : H ↦ (ascDegRevLex m).toSyn
          ((ascDegRevLex m).degree (evalZeroAlgHom K m (q h) * evalZeroAlgHom K m h.1))) hTne
      have hh₀q := (Finset.mem_filter.mp hh₀T).2.1
      have hh₀ev0 := (heval_deg h₀.1 (Finset.mem_filter.mp hh₀T).2.2).1
      have hdvd_T : ∀ h ∈ T, ((ascDegRevLex (m + 1)).degree h.1).PommaretDvd
          (((ascDegRevLex m).degree
            (evalZeroAlgHom K m (q h) * evalZeroAlgHom K m h.1)).mapDomain Fin.succ) :=
        fun h hhT ↦ by
        have hhq := (Finset.mem_filter.mp hhT).2.1
        have hhpos := (Finset.mem_filter.mp hhT).2.2
        rw [(ascDegRevLex m).degree_mul hhq (heval_deg h.1 hhpos).1, Finsupp.mapDomain_add,
          (heval_deg h.1 hhpos).2]
        refine Finsupp.pommaretDvd_iff_exists_add.mpr
          ⟨((ascDegRevLex m).degree (evalZeroAlgHom K m (q h))).mapDomain Fin.succ, add_comm _ _,
            fun hne i hi ↦ ?_⟩
        have hmem := (ascDegRevLex m).degree_mem_support hhq
        rw [mem_support_iff, coeff_evalZeroAlgHom] at hmem
        exact hqsupp h _ (mem_support_iff.mpr hmem) hne i hi
      set δ := (ascDegRevLex m).degree (evalZeroAlgHom K m (q h₀) * evalZeroAlgHom K m h₀.1)
      have hlt_other : ∀ h ∈ T, h ≠ h₀ →
          (ascDegRevLex m).toSyn ((ascDegRevLex m).degree
            (evalZeroAlgHom K m (q h) * evalZeroAlgHom K m h.1)) < (ascDegRevLex m).toSyn δ := by
        intro h hhT hne
        refine lt_of_le_of_ne (hmax h hhT) fun heq ↦ hne ?_
        have h1 := ((ascDegRevLex m).toSyn.injective heq) ▸ hdvd_T h hhT
        have h2 := hdvd_T h₀ hh₀T
        have hU : δ.mapDomain Fin.succ ∈
            (monomialUpperSet ((ascDegRevLex (m + 1)).initialIdeal I) : Set _) :=
          (monomialUpperSet _).upper h2.le
            (monomial_degree_mem_initialIdeal (hH.1 h₀.1 h₀.2).1 (hH.1 h₀.1 h₀.2).2)
        exact Subtype.ext (hH.2.1 h.2 h₀.2 ((hH.2.2.2 _ hU).unique
          ⟨Finset.mem_image_of_mem _ h.2, h1⟩ ⟨Finset.mem_image_of_mem _ h₀.2, h2⟩))
      have hdeg_p : (ascDegRevLex m).degree (evalZeroAlgHom K m f) = δ :=
        (ascDegRevLex m).toSyn.injective <| le_antisymm
          (by rw [hpeq]; refine (ascDegRevLex m).degree_le_iff.mpr fun γ hγ ↦ ?_
              obtain ⟨h, _, hγh⟩ := Finset.mem_biUnion.mp (support_sum hγ)
              by_cases hhT : h ∈ T
              · exact ((ascDegRevLex m).le_degree hγh).trans (hmax h hhT)
              · exfalso; by_cases hhpos : h.1 ∈ Hpos
                · have hq0 : evalZeroAlgHom K m (q h) = 0 := by_contra fun hne ↦
                    hhT (Finset.mem_filter.mpr ⟨Finset.mem_attach _ h, hne, hhpos⟩)
                  simp [hq0] at hγh
                · rw [hzero_kill h.1 h.2 hhpos, mul_zero] at hγh; simp at hγh)
          ((ascDegRevLex m).le_degree <| mem_support_iff.mpr <| by
            rw [hpeq, coeff_sum, Finset.sum_eq_single h₀ (fun h _ hne ↦ by
              by_cases hhT : h ∈ T
              · exact notMem_support_iff.mp fun hmem ↦
                  not_lt_of_ge ((ascDegRevLex m).le_degree hmem) (hlt_other h hhT hne)
              · by_cases hhpos : h.1 ∈ Hpos
                · have hq0 : evalZeroAlgHom K m (q h) = 0 := by_contra fun hne' ↦
                    hhT (Finset.mem_filter.mpr ⟨Finset.mem_attach _ h, hne', hhpos⟩)
                  simp [hq0]
                · rw [hzero_kill h.1 h.2 hhpos, mul_zero]; simp)
              (fun hnot ↦ absurd (Finset.mem_attach _ _) hnot)]
            exact (ascDegRevLex m).leadingCoeff_ne_zero_iff.mpr (mul_ne_zero hh₀q hh₀ev0))
      have hδβ : δ ≤ β := hdeg_p ▸ hpβ
      exact (monomialUpperSet _).upper
        ((hdvd_T h₀ hh₀T).le.trans (Finsupp.mapDomain_mono hδβ))
        (monomial_degree_mem_initialIdeal (hH.1 h₀.1 h₀.2).1 (hH.1 h₀.1 h₀.2).2)
    · intro hβmap
      obtain ⟨α, ⟨hαimg, hαdvd⟩, _⟩ := hH.2.2.2 _ hβmap
      obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hαimg
      have hdeg0 : (ascDegRevLex (m + 1)).degree h 0 = 0 := Nat.eq_zero_of_le_zero <| by
        have h0 := hαdvd.le 0
        rwa [Finsupp.mapDomain_of_notMem_range (f := Fin.succ) (a := 0) β
          (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)] at h0
      have hhpos : h ∈ Hpos := Finset.mem_filter.mpr ⟨hhH, fun hne ↦
        Fin.pos_iff_ne_zero.mpr fun h0 ↦ Finsupp.apply_minClass_ne_zero _ hne (h0 ▸ hdeg0)⟩
      refine monomial_mem_initialIdeal_iff.mpr ⟨evalZeroAlgHom K m h,
        Ideal.mem_map_of_mem _ (hH.1 h hhH).1, (heval_deg h hhpos).1, fun i ↦ ?_⟩
      have hle := hαdvd.le i.succ
      rwa [← (heval_deg h hhpos).2, Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m),
        Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)] at hle
  have hpmd_succ : ∀ α β : Fin m →₀ ℕ,
      α.PommaretDvd β ↔ (α.mapDomain Fin.succ).PommaretDvd (β.mapDomain Fin.succ) := fun α β ↦ by
    have hle_iff : α ≤ β ↔ α.mapDomain Fin.succ ≤ β.mapDomain Fin.succ :=
      ⟨fun h ↦ Finsupp.mapDomain_mono h, fun h i ↦ by
        simpa [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)] using h i.succ⟩
    refine ⟨fun ⟨hle, hgt⟩ ↦ ⟨hle_iff.mp hle, fun hαs i hi ↦ ?_⟩,
      fun ⟨hle, hgt⟩ ↦ ⟨hle_iff.mpr hle, fun hα i hi ↦ ?_⟩⟩
    · have hα : α ≠ 0 := fun h ↦ hαs (by simp [h])
      rw [minClass_mapDomain_succ hα hαs] at hi
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
      · exact absurd hi (Fin.not_lt_zero _)
      · simp [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m),
          hgt hα k (Fin.succ_lt_succ_iff.mp hi)]
    · have hαs : α.mapDomain Fin.succ ≠ 0 := fun h ↦ hα <|
        (Finsupp.mapDomain_injective (Fin.succ_injective m)) (by simpa using h)
      have := hgt hαs i.succ ((minClass_mapDomain_succ hα hαs).symm ▸ Fin.succ_lt_succ_iff.mpr hi)
      simpa [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)] using this
  refine ⟨hinj, ⟨fun g hg ↦ ?_, hinj_deg, fun α hα ↦ ?_, fun β hβ ↦ ?_⟩, fun g hg ↦ ?_⟩
  · obtain ⟨h, hhpos, rfl⟩ := Finset.mem_image.mp hg
    exact ⟨Ideal.mem_map_of_mem _ (hH.1 h (Finset.mem_filter.mp hhpos).1).1, (heval_deg h hhpos).1⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨h, hhpos, rfl⟩ := Finset.mem_image.mp hg
    exact monomial_degree_mem_initialIdeal
      (Ideal.mem_map_of_mem _ (hH.1 h (Finset.mem_filter.mp hhpos).1).1) (heval_deg h hhpos).1
  · obtain ⟨α, ⟨hαimg, hαdvd⟩, hαuniq⟩ := hH.2.2.2 _ ((hmem_in β).mp hβ)
    obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hαimg
    have hdeg0 : (ascDegRevLex (m + 1)).degree h 0 = 0 := Nat.eq_zero_of_le_zero <| by
      have h0 := hαdvd.le 0
      rwa [Finsupp.mapDomain_of_notMem_range (f := Fin.succ) (a := 0) β
        (by rintro ⟨i, hi⟩; exact Fin.succ_ne_zero i hi)] at h0
    have hhpos : h ∈ Hpos := Finset.mem_filter.mpr ⟨hhH, fun hne ↦
      Fin.pos_iff_ne_zero.mpr fun h0 ↦ Finsupp.apply_minClass_ne_zero _ hne (h0 ▸ hdeg0)⟩
    refine ⟨(ascDegRevLex m).degree (evalZeroAlgHom K m h),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hhpos),
        (hpmd_succ _ _).mpr ((heval_deg h hhpos).2.symm ▸ hαdvd)⟩, ?_⟩
    rintro γ ⟨hγimg, hγdvd⟩
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hγimg
    obtain ⟨h', hh'pos, rfl⟩ := Finset.mem_image.mp hg
    have hEq := hαuniq ((ascDegRevLex (m + 1)).degree h')
      ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hh'pos).1,
        (heval_deg h' hh'pos).2 ▸ (hpmd_succ _ _).mp hγdvd⟩
    exact (Finsupp.mapDomain_injective (Fin.succ_injective m))
      ((heval_deg h' hh'pos).2.trans (hEq.trans (heval_deg h hhpos).2.symm))
  · obtain ⟨h, hhpos, rfl⟩ := Finset.mem_image.mp hg
    have hdeg_eq : ((ascDegRevLex m).degree (evalZeroAlgHom K m h)).degree =
        ((ascDegRevLex (m + 1)).degree h).degree := by
      rw [← (heval_deg h hhpos).2, degree_mapDomain_succ]
    rw [hdeg_eq]; exact isHomogeneous_evalZeroAlgHom (hH_hom h (Finset.mem_filter.mp hhpos).1)

/-- Dividing a polynomial `f` by `X 0` when every monomial in `f` has positive `0`-th exponent:
`f = X 0 * divXZero f`. -/
noncomputable def divXZero (f : MvPolynomial (Fin (m + 1)) K) : MvPolynomial (Fin (m + 1)) K :=
  ∑ α ∈ f.support, monomial (α - Finsupp.single 0 1) (f.coeff α)

lemma divXZero_def (f : MvPolynomial (Fin (m + 1)) K) :
    divXZero f = ∑ α ∈ f.support, monomial (α - Finsupp.single 0 1) (f.coeff α) := by
  rw [divXZero]

lemma X_zero_mul_divXZero {f : MvPolynomial (Fin (m + 1)) K} (hf : ∀ α ∈ f.support, 0 < α 0) :
    X (0 : Fin (m + 1)) * divXZero f = f := by
  classical
  conv_rhs => rw [f.as_sum]
  rw [divXZero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hle : Finsupp.single (0 : Fin (m + 1)) 1 ≤ α := Finsupp.single_le_iff.mpr (hf α hα)
  rw [X, monomial_mul_monomial, one_mul, add_comm (Finsupp.single (0 : Fin (m + 1)) 1),
    tsub_add_cancel_of_le hle]

lemma divXZero_ne_zero {f : MvPolynomial (Fin (m + 1)) K} (hf0 : f ≠ 0)
    (hf : ∀ α ∈ f.support, 0 < α 0) : divXZero f ≠ 0 := fun h0 ↦
  hf0 (by rw [← X_zero_mul_divXZero hf, h0, mul_zero])

lemma degree_divXZero {mo : MonomialOrder (Fin (m + 1))} {f : MvPolynomial (Fin (m + 1)) K}
    (hf0 : f ≠ 0) (hf : ∀ α ∈ f.support, 0 < α 0) :
    mo.degree (divXZero f) = mo.degree f - Finsupp.single 0 1 := by
  classical
  have hdeg := congr_arg mo.degree (X_zero_mul_divXZero hf)
  rw [mo.degree_mul (X_ne_zero 0) (divXZero_ne_zero hf0 hf), X, mo.degree_monomial,
    ite_eq_right (one_ne_zero (α := K))] at hdeg
  rw [← hdeg, add_tsub_cancel_left]

lemma isHomogeneous_divXZero {d : ℕ} {f : MvPolynomial (Fin (m + 1)) K}
    (hf_hom : f.IsHomogeneous d) (hf : ∀ α ∈ f.support, 0 < α 0) :
    (divXZero f).IsHomogeneous (d - 1) := by
  classical
  intro β hβ
  rw [divXZero, coeff_sum] at hβ
  obtain ⟨α, hα, hc⟩ :
      ∃ α ∈ f.support, (monomial (α - Finsupp.single 0 1) (f.coeff α)).coeff β ≠ 0 :=
    by_contra fun hall ↦ hβ (Finset.sum_eq_zero (by push Not at hall; exact hall))
  rw [coeff_monomial] at hc
  split_ifs at hc with heq
  · have hβw : Finsupp.weight (1 : Fin (m + 1) → ℕ) β = β.degree :=
      (DFunLike.congr_fun (Finsupp.degree_eq_weight_one (σ := Fin (m + 1))) β).symm
    rw [hβw, ← heq]
    have hle : Finsupp.single (0 : Fin (m + 1)) 1 ≤ α := Finsupp.single_le_iff.mpr (hf α hα)
    have h1 := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single] at h1
    have hαd : α.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hf_hom (mem_support_iff.mp hα)
    omega
  · exact absurd rfl hc

/-- **Colon ideal by `X 0` via Pommaret basis (for `ascDegRevLex`).** Let `I` be a homogeneous
ideal of `K[Fin (m + 1)]` with homogeneous Pommaret basis `H` w.r.t. `ascDegRevLex (m + 1)`.
Let `H₀ = {h ∈ H | deg h 0 > 0}` and `Hpos = {h ∈ H | deg h 0 = 0}`.
Then `H' = (H₀.image divXZero) ∪ Hpos` is a homogeneous Gröbner basis of `I.colon {X 0}`,
`(ascDegRevLex (m + 1)).initialIdeal (I.colon {X 0})` is quasi-stable, and the unique Pommaret
basis of `I.colon {X 0}` is a subset `H'' ⊆ H'` (strict inclusion can occur, e.g. for
`I = ⟨X 1 ^ 2, X 0 * X 1⟩` where `H' = {X 1, X 1 ^ 2}` and `H'' = {X 1}`). -/
theorem IsPommaretBasis.colon_X_zero [DecidableEq (MvPolynomial (Fin (m + 1)) K)]
    {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hH : (ascDegRevLex (m + 1)).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex (m + 1)).degree h).degree) :
    let mo := ascDegRevLex (m + 1)
    let H₀ := H.filter (fun h ↦ 0 < mo.degree h 0)
    let Hpos := H.filter (fun h ↦ mo.degree h 0 = 0)
    let H' := H₀.image divXZero ∪ Hpos
    let J := I.colon ({X (0 : Fin (m + 1))} : Set _)
    mo.IsGroebnerBasis (H' : Set (MvPolynomial (Fin (m + 1)) K)) J ∧
      IsQuasiStable (mo.initialIdeal J) ∧
      (∃ H'' : Finset (MvPolynomial (Fin (m + 1)) K), H'' ⊆ H' ∧
        mo.IsPommaretBasis H'' J ∧ ∀ g ∈ H'', g.IsHomogeneous (mo.degree g).degree) := by
  classical
  intro mo H₀ Hpos H' J
  have hH₀_pos : ∀ h ∈ H₀, ∀ α ∈ h.support, 0 < α 0 := fun h hh ↦
    (X_zero_dvd_of_ascDegRevLex_degree_pos (hH_hom h (Finset.mem_filter.mp hh).1)
      (hH.1 h (Finset.mem_filter.mp hh).1).2 (Finset.mem_filter.mp hh).2).1
  have hH₀_memJ : ∀ h ∈ H₀, divXZero h ∈ J := fun h hh ↦ by
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, X_zero_mul_divXZero (hH₀_pos h hh)]
    exact (hH.1 h (Finset.mem_filter.mp hh).1).1
  have hH₀_ne0 : ∀ h ∈ H₀, divXZero h ≠ 0 := fun h hh ↦
    divXZero_ne_zero (hH.1 h (Finset.mem_filter.mp hh).1).2 (hH₀_pos h hh)
  have hH₀_deg : ∀ h ∈ H₀, mo.degree (divXZero h) = mo.degree h - Finsupp.single 0 1 := fun h hh ↦
    degree_divXZero (hH.1 h (Finset.mem_filter.mp hh).1).2 (hH₀_pos h hh)
  have hH'_sub : ∀ g ∈ H', g ∈ J ∧ g ≠ 0 ∧ g.IsHomogeneous (mo.degree g).degree := fun g hg ↦ by
    rcases Finset.mem_union.mp hg with hg0 | hgpos
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg0
      have hhH := (Finset.mem_filter.mp hh).1
      have hdeg_eq : (mo.degree (divXZero h)).degree = (mo.degree h).degree - 1 := by
        rw [hH₀_deg h hh]
        have hle : Finsupp.single (0 : Fin (m + 1)) 1 ≤ mo.degree h :=
          Finsupp.single_le_iff.mpr (Finset.mem_filter.mp hh).2
        have h1 := congr_arg Finsupp.degree (tsub_add_cancel_of_le hle)
        rw [map_add, Finsupp.degree_single] at h1; omega
      exact ⟨hH₀_memJ h hh, hH₀_ne0 h hh,
        hdeg_eq ▸ isHomogeneous_divXZero (hH_hom h hhH) (hH₀_pos h hh)⟩
    · have hhH := (Finset.mem_filter.mp hgpos).1
      exact ⟨by
          rw [Submodule.mem_colon_singleton, smul_eq_mul]
          exact I.mul_mem_right _ (hH.1 g hhH).1,
        (hH.1 g hhH).2, hH_hom g hhH⟩
  have hsub_le : ∀ {α β : Fin (m + 1) →₀ ℕ}, α ≤ β + Finsupp.single 0 1 →
      α - Finsupp.single 0 1 ≤ β := fun {α β} h j ↦ by
    rw [Finsupp.tsub_apply]; have hj := h j; rw [Finsupp.add_apply] at hj
    by_cases hj0 : j = 0
    · subst hj0; rw [Finsupp.single_eq_same] at hj ⊢; omega
    · rw [Finsupp.single_eq_of_ne hj0] at hj ⊢; omega
  have hle_of_deg0 : ∀ {α β : Fin (m + 1) →₀ ℕ},
      α 0 = 0 → α ≤ β + Finsupp.single 0 1 → α ≤ β := fun {α β} h0 h j ↦ by
    have hj := h j; rw [Finsupp.add_apply] at hj
    by_cases hj0 : j = 0
    · subst hj0; rw [h0]; exact Nat.zero_le _
    · rw [Finsupp.single_eq_of_ne hj0, add_zero] at hj; exact hj
  have hU_J : ∀ α : Fin (m + 1) →₀ ℕ,
      α ∈ monomialUpperSet (mo.initialIdeal J) ↔
        α + Finsupp.single 0 1 ∈ monomialUpperSet (mo.initialIdeal I) := fun α ↦ by
    constructor
    · intro hα
      obtain ⟨f, hfJ, hf0, hfα⟩ := monomial_mem_initialIdeal_iff.mp hα
      have hXfI : X (0 : Fin (m + 1)) * f ∈ I := by
        rw [mul_comm]; exact Submodule.mem_colon_singleton.mp hfJ
      refine monomial_mem_initialIdeal_iff.mpr ⟨X 0 * f, hXfI, mul_ne_zero (X_ne_zero 0) hf0, ?_⟩
      rw [mo.degree_mul (X_ne_zero 0) hf0, X, mo.degree_monomial,
        ite_eq_right (one_ne_zero (α := K)), add_comm (Finsupp.single (0 : Fin (m + 1)) 1)]
      exact add_le_add hfα le_rfl
    · intro hα1
      obtain ⟨β, ⟨hβimg, hβdvd⟩, _⟩ := hH.2.2.2 _ hα1
      obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hβimg
      by_cases hh0 : 0 < mo.degree h 0
      · have hhH₀ : h ∈ H₀ := Finset.mem_filter.mpr ⟨hhH, hh0⟩
        exact monomial_mem_initialIdeal_iff.mpr ⟨divXZero h, hH₀_memJ h hhH₀, hH₀_ne0 h hhH₀,
          (hH₀_deg h hhH₀).symm ▸ hsub_le hβdvd.le⟩
      · exact monomial_mem_initialIdeal_iff.mpr ⟨h, by
            rw [Submodule.mem_colon_singleton, smul_eq_mul]
            exact I.mul_mem_right _ (hH.1 h hhH).1,
          (hH.1 h hhH).2, hle_of_deg0 (Nat.eq_zero_of_not_pos hh0) hβdvd.le⟩
  have hGB : mo.IsGroebnerBasis (H' : Set (MvPolynomial (Fin (m + 1)) K)) J := by
    refine (isGroebnerBasis_iff_forall_exists_degree_le_degree
      (fun g _ hg0 ↦ mo.isUnit_leadingCoeff.mpr hg0)).mpr ⟨fun g hg ↦ (hH'_sub g hg).1, ?_⟩
    intro f hfJ hf0
    obtain ⟨β, ⟨hβimg, hβdvd⟩, _⟩ :=
      hH.2.2.2 _ ((hU_J (mo.degree f)).mp (monomial_degree_mem_initialIdeal hfJ hf0))
    obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hβimg
    by_cases hh0 : 0 < mo.degree h 0
    · have hhH₀ : h ∈ H₀ := Finset.mem_filter.mpr ⟨hhH, hh0⟩
      exact ⟨divXZero h, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH₀), hH₀_ne0 h hhH₀,
        (hH₀_deg h hhH₀).symm ▸ hsub_le hβdvd.le⟩
    · have hhpos : h ∈ Hpos := Finset.mem_filter.mpr ⟨hhH, Nat.eq_zero_of_not_pos hh0⟩
      exact ⟨h, Finset.mem_union_right _ hhpos, (hH.1 h hhH).2,
        hle_of_deg0 (Nat.eq_zero_of_not_pos hh0) hβdvd.le⟩
  have hqsI : IsQuasiStable (mo.initialIdeal I) :=
    (isQuasiStable_iff_exists_isMonomialPommaretBasis (isMonomialIdeal_initialIdeal mo I)).mpr
      ⟨H.image mo.degree, hH.2.2⟩
  have hqsJ : IsQuasiStable (mo.initialIdeal J) := by
    refine ⟨isMonomialIdeal_initialIdeal mo J, fun α hα hαJ i hi ↦ ?_⟩
    have hα1I := (hU_J α).mp hαJ
    have hα10 : α + Finsupp.single 0 1 ≠ 0 := fun h ↦ by
      have := congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f 0) h; simp at this
    have hmin0 : Finsupp.minClass (α + Finsupp.single 0 1) hα10 = 0 :=
      (Finsupp.minClass_eq_iff hα10).mpr ⟨by simp, fun _ hj ↦ absurd hj (Fin.not_lt_zero _)⟩
    by_cases hα0 : α 0 = 0
    · set k := Finsupp.minClass α hα
      have hk0 : 0 < k := Fin.pos_iff_ne_zero.mpr fun h0 ↦
        Finsupp.apply_minClass_ne_zero α hα (by simpa [k, h0] using hα0)
      obtain ⟨s₀, hs₀⟩ := hqsI.2 _ hα10 hα1I k (hmin0.symm ▸ hk0)
      have hstep0 : α + Finsupp.single k s₀ ∈ monomialUpperSet (mo.initialIdeal I) := by
        rwa [hmin0, add_tsub_cancel_right] at hs₀
      have hloop : ∀ t : ℕ, t ≤ α k + s₀ →
          ∃ S : ℕ, α - Finsupp.single k (t - s₀) + Finsupp.single k (s₀ - t) +
            Finsupp.single i S ∈ monomialUpperSet (mo.initialIdeal I) := fun t ↦ by
        induction t with
        | zero => intro _; exact ⟨0, by simpa using hstep0⟩
        | succ t ih =>
          intro ht; obtain ⟨S, hS⟩ := ih (Nat.le_of_succ_le ht)
          set γ :=
            α - Finsupp.single k (t - s₀) + Finsupp.single k (s₀ - t) + Finsupp.single i S
          have hγk_pos : 0 < γ k := by
            simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne (ne_of_lt hi), add_zero]; omega
          have hγ0 : γ ≠ 0 := fun h ↦ by
            have := congr_arg (fun f : Fin (m + 1) →₀ ℕ ↦ f k) h; simp at this; omega
          have hγmin : Finsupp.minClass γ hγ0 = k := (Finsupp.minClass_eq_iff hγ0).mpr
            ⟨Nat.pos_iff_ne_zero.mp hγk_pos, fun j hj ↦ by
              simp [γ, Finsupp.apply_eq_zero_of_lt_minClass hα hj,
                Finsupp.single_eq_of_ne (ne_of_lt hj),
                Finsupp.single_eq_of_ne (ne_of_lt (lt_trans hj hi))]⟩
          obtain ⟨s', hs'⟩ := hqsI.2 γ hγ0 hS i (hγmin.symm ▸ hi)
          refine ⟨S + s', ?_⟩
          have heq : γ - Finsupp.single k 1 + Finsupp.single i s' =
              α - Finsupp.single k (t + 1 - s₀) + Finsupp.single k (s₀ - (t + 1)) +
                Finsupp.single i (S + s') := by
            ext j; simp only [γ, Finsupp.add_apply, Finsupp.tsub_apply]
            by_cases hjk : j = k
            · subst hjk; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (ne_of_lt hi),
                add_zero]; omega
            · by_cases hji : j = i
              · subst hji; simp only [Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne (ne_of_gt hi), Nat.sub_zero, add_zero]; omega
              · simp [Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_of_ne hji]
          rwa [hγmin, heq] at hs'
      have hαk_pos : 0 < α k := Finsupp.apply_minClass_pos α hα
      obtain ⟨S, hS⟩ := hloop (s₀ + 1) (by omega)
      refine ⟨S, (hU_J _).mpr ((monomialUpperSet _).upper le_self_add ?_)⟩
      have heq : α - Finsupp.single k (s₀ + 1 - s₀) + Finsupp.single k (s₀ - (s₀ + 1)) +
          Finsupp.single i S = α - Finsupp.single k 1 + Finsupp.single i S := by simp
      rwa [heq] at hS
    · have hminα : Finsupp.minClass α hα = 0 :=
        (Finsupp.minClass_eq_iff hα).mpr ⟨hα0, fun _ hj ↦ absurd hj (Fin.not_lt_zero _)⟩
      obtain ⟨s, hs⟩ := hqsI.2 _ hα10 hα1I i (hmin0.symm ▸ (hminα ▸ hi))
      refine ⟨s, (hU_J _).mpr ?_⟩
      have heq : α + Finsupp.single 0 1 - Finsupp.single 0 1 + Finsupp.single i s =
          α - Finsupp.single 0 1 + Finsupp.single i s + Finsupp.single 0 1 := by
        ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
        by_cases hj0 : j = 0
        · subst hj0; simp only [Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (ne_of_lt (hminα ▸ hi)), add_zero]; omega
        · simp [Finsupp.single_eq_of_ne hj0]
      rw [hminα]; rwa [hmin0, heq] at hs
  obtain ⟨EJ, hEJ⟩ :=
    (isQuasiStable_iff_exists_isMonomialPommaretBasis (isMonomialIdeal_initialIdeal mo J)).mp hqsJ
  have hEJ_sub : ∀ β ∈ EJ, ∃ g ∈ H', mo.degree g = β := fun β hβEJ ↦ by
    by_cases hJtop : J = ⊤
    · have h0EJ : β = 0 := by
        have h0mb : IsMonomialPommaretBasis ({0} : Finset (Fin (m + 1) →₀ ℕ))
            (monomialUpperSet (mo.initialIdeal J) : Set _) :=
          ⟨fun _ _ ↦ by
              rw [hJtop, initialIdeal_top]; exact mem_monomialUpperSet_iff.mpr Submodule.mem_top,
            fun γ _ ↦ ⟨0, ⟨Finset.mem_singleton_self 0, .zero_left γ⟩,
              fun _ h ↦ Finset.mem_singleton.mp h.1⟩⟩
        rw [hEJ.unique h0mb] at hβEJ; exact Finset.mem_singleton.mp hβEJ
      subst h0EJ
      have h1 : Finsupp.single 0 1 ∈ monomialUpperSet (mo.initialIdeal I) := by
        simpa using (hU_J 0).mp (by
          rw [hJtop, initialIdeal_top]; exact mem_monomialUpperSet_iff.mpr Submodule.mem_top)
      obtain ⟨α, ⟨hαimg, hαdvd⟩, _⟩ := hH.2.2.2 _ h1
      obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hαimg
      by_cases hh0 : 0 < mo.degree h 0
      · have hhH₀ : h ∈ H₀ := Finset.mem_filter.mpr ⟨hhH, hh0⟩
        refine ⟨divXZero h, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH₀), ?_⟩
        rw [hH₀_deg h hhH₀]; exact le_antisymm (hsub_le (by simpa using hαdvd.le)) bot_le
      · have hhpos : h ∈ Hpos := Finset.mem_filter.mpr ⟨hhH, Nat.eq_zero_of_not_pos hh0⟩
        exact ⟨h, Finset.mem_union_right _ hhpos,
          le_antisymm (hle_of_deg0 (Nat.eq_zero_of_not_pos hh0) (by simpa using hαdvd.le)) bot_le⟩
    · obtain ⟨hβU, hβ0, hβsub⟩ :=
        (hEJ.mem_iff_sub_notMem (by rwa [ne_eq, initialIdeal_eq_top_iff])).mp hβEJ
      obtain ⟨α, ⟨hαimg, hαdvd⟩, _⟩ := hH.2.2.2 _ ((hU_J β).mp hβU)
      obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hαimg
      by_cases hh0 : 0 < mo.degree h 0
      · have hhH₀ : h ∈ H₀ := Finset.mem_filter.mpr ⟨hhH, hh0⟩
        refine ⟨divXZero h, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH₀), ?_⟩
        rw [hH₀_deg h hhH₀]
        have hhne : mo.degree h ≠ 0 := fun h0 ↦ by simp [h0] at hh0
        have hmin0 : Finsupp.minClass (mo.degree h) hhne = 0 :=
          (Finsupp.minClass_eq_iff hhne).mpr ⟨Nat.pos_iff_ne_zero.mp hh0,
            fun _ hi ↦ absurd hi (Fin.not_lt_zero _)⟩
        have hle := hsub_le hαdvd.le
        ext j; by_cases hj0 : j = 0
        · subst hj0; by_contra hne_j
          have hlt_j : (mo.degree h - Finsupp.single 0 1 : Fin (m + 1) →₀ ℕ) 0 < β 0 :=
            lt_of_le_of_ne (hle 0) hne_j
          rw [Finsupp.tsub_apply, Finsupp.single_eq_same] at hlt_j
          have hminβ : Finsupp.minClass β hβ0 = 0 :=
            (Finsupp.minClass_eq_iff hβ0).mpr ⟨by omega, fun _ hi ↦ absurd hi (Fin.not_lt_zero _)⟩
          have hle_sub : mo.degree h - Finsupp.single 0 1 ≤ β - Finsupp.single 0 1 := fun i ↦ by
            rw [Finsupp.tsub_apply, Finsupp.tsub_apply]; by_cases hi0 : i = 0
            · subst hi0
              rw [Finsupp.single_eq_same]; omega
            · have hlei := hle i
              rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi0, Nat.sub_zero] at hlei
              rw [Finsupp.single_eq_of_ne hi0, Nat.sub_zero]; exact hlei
          exact hβsub (hminβ.symm ▸ (monomialUpperSet _).upper hle_sub
            (hH₀_deg h hhH₀ ▸ monomial_degree_mem_initialIdeal (hH₀_memJ h hhH₀) (hH₀_ne0 h hhH₀)))
        · have heq_j := hαdvd.2 hhne j (hmin0.symm ▸ Fin.pos_iff_ne_zero.mpr hj0)
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj0, add_zero] at heq_j
          rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj0, Nat.sub_zero, ← heq_j]
      · have hdeg0 := Nat.eq_zero_of_not_pos hh0
        have hhpos : h ∈ Hpos := Finset.mem_filter.mpr ⟨hhH, hdeg0⟩
        refine ⟨h, Finset.mem_union_right _ hhpos, ?_⟩
        have hhJ : mo.degree h ∈ monomialUpperSet (mo.initialIdeal J) :=
          monomial_degree_mem_initialIdeal
            (hH'_sub h (Finset.mem_union_right _ hhpos)).1 (hH.1 h hhH).2
        have hle := hle_of_deg0 hdeg0 hαdvd.le
        have hβ0_eq : β 0 = 0 := by_contra fun hne0 ↦ by
          have hminβ : Finsupp.minClass β hβ0 = 0 :=
            (Finsupp.minClass_eq_iff hβ0).mpr ⟨hne0, fun _ hi ↦ absurd hi (Fin.not_lt_zero _)⟩
          have hle_sub : mo.degree h ≤ β - Finsupp.single 0 1 := fun j ↦ by
            rw [Finsupp.tsub_apply]; by_cases hj0 : j = 0
            · subst hj0; rw [hdeg0]; exact Nat.zero_le _
            · rw [Finsupp.single_eq_of_ne hj0, Nat.sub_zero]; exact hle j
          exact hβsub (hminβ.symm ▸ (monomialUpperSet _).upper hle_sub hhJ)
        have hpmd : (mo.degree h).PommaretDvd β := ⟨hle, fun hhne j hj ↦ by
          have h1 := hαdvd.2 hhne j hj
          have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hj)
          rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hj0, add_zero] at h1⟩
        have hhne : mo.degree h ≠ 0 := fun h0 ↦
          zero_notMem_monomialUpperSet_of_ne_top (by rwa [ne_eq, initialIdeal_eq_top_iff])
            (h0 ▸ hhJ)
        exact eq_of_pommaretDvd_of_sub_notMem hβ0 hhne hhJ hβsub hpmd
  choose pick hpickMem hpickDeg using fun β : EJ ↦ hEJ_sub β.1 β.2
  let H'' : Finset (MvPolynomial (Fin (m + 1)) K) := EJ.attach.image pick
  have hH''_sub : H'' ⊆ H' :=
    fun g hg ↦ let ⟨β, _, hβ⟩ := Finset.mem_image.mp hg; hβ ▸ hpickMem β
  have hH''_img : H''.image mo.degree = EJ := by
    ext α; simp only [H'', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨by rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩; rwa [hpickDeg ⟨β, hβ⟩],
      fun hα ↦ ⟨pick ⟨α, hα⟩, ⟨α, hα, rfl⟩, hpickDeg ⟨α, hα⟩⟩⟩
  refine ⟨hGB, hqsJ, H'', hH''_sub, ⟨fun g hg ↦ ⟨(hH'_sub g (hH''_sub hg)).1,
    (hH'_sub g (hH''_sub hg)).2.1⟩, fun g₁ hg₁ g₂ hg₂ hdeg ↦ ?_, hH''_img ▸ hEJ⟩,
    fun g hg ↦ (hH'_sub g (hH''_sub hg)).2.2⟩
  obtain ⟨β₁, _, rfl⟩ := Finset.mem_image.mp hg₁
  obtain ⟨β₂, _, rfl⟩ := Finset.mem_image.mp hg₂
  rw [show β₁ = β₂ from Subtype.ext (by rw [← hpickDeg β₁, ← hpickDeg β₂, hdeg])]

private lemma smul_mk_eq {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (c : K) (p : MvPolynomial (Fin (m + 1)) K) :
    c • Ideal.Quotient.mk I p = Ideal.Quotient.mk I (C c * p) := by
  change c • (Ideal.Quotient.mkₐ K I) p = (Ideal.Quotient.mkₐ K I) (C c * p)
  rw [← map_smul, smul_eq_C_mul]

private lemma support_X_zero_mul_involutive {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    {r : H → MvPolynomial (Fin (m + 1)) K}
    (hrsupp : ∀ (h : H) (γ : Fin (m + 1) →₀ ℕ), γ ∈ (r h).support →
      ∀ (hne : (ascDegRevLex (m + 1)).degree h.1 ≠ 0) (i : Fin (m + 1)),
        i ∈ γ.support → i ≤ Finsupp.minClass _ hne) :
    ∀ (h : H) (γ : Fin (m + 1) →₀ ℕ), γ ∈ (X (0 : Fin (m + 1)) * r h).support →
      ∀ (hne : (ascDegRevLex (m + 1)).degree h.1 ≠ 0) (i : Fin (m + 1)),
        i ∈ γ.support → i ≤ Finsupp.minClass _ hne := fun h γ hγ hne i hi ↦ by
  by_cases hi0 : i = 0
  · subst hi0; exact Fin.zero_le _
  · have hXc := mem_support_iff.mp hγ
    rw [X, coeff_monomial_mul'] at hXc
    split_ifs at hXc with hle
    · refine hrsupp h _ (mem_support_iff.mpr (by simpa using hXc)) hne i
        (Finsupp.mem_support_iff.mpr ?_)
      rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hi0, Nat.sub_zero]
      exact Finsupp.mem_support_iff.mp hi
    · exact absurd rfl hXc

private lemma sum_H0_mul_eq [DecidableEq (MvPolynomial (Fin (m + 1)) K)]
    {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    (H₀ : Finset (MvPolynomial (Fin (m + 1)) K)) (hsub : H₀ ⊆ H)
    (hH₀_pos : ∀ h ∈ H₀, ∀ α ∈ h.support, 0 < α 0) (c : H₀ → K) :
    ∑ h : H₀, X (0 : Fin (m + 1)) * (C (c h) * divXZero h.1) =
      ∑ h ∈ H.attach, (if hh : h.1 ∈ H₀ then C (c ⟨h.1, hh⟩) else 0) * h.1 := by
  symm
  rw [← Finset.sum_filter_of_ne (p := fun h : H ↦ h.1 ∈ H₀) fun h _ hne ↦ by
    by_contra hnot; exact hne (by simp [hnot])]
  refine Finset.sum_bij (fun h hh ↦ ⟨h.1, (Finset.mem_filter.mp hh).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hab ↦ Subtype.ext (by simpa using congr_arg (fun x : H₀ ↦ x.1) hab))
    (fun b _ ↦ ⟨⟨b.1, hsub b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, b.2⟩, rfl⟩)
    (fun a ha ↦ ?_)
  have ha₀ : a.1 ∈ H₀ := (Finset.mem_filter.mp ha).2
  simp only [ha₀, ↓reduceDIte, mul_left_comm (X (0 : Fin (m + 1))),
    X_zero_mul_divXZero (hH₀_pos a.1 ha₀)]

/-- **Annihilator `K`-basis via Pommaret basis.** For a homogeneous ideal `I` of `K[Fin (m + 1)]`
with homogeneous Pommaret basis `H` w.r.t. `ascDegRevLex (m + 1)`, let
`H₀ = {h ∈ H | 0 < deg h 0}`. Then the cosets `{Ideal.Quotient.mk I (divXZero h) | h ∈ H₀}` form
a `K`-basis of `annihilatorXZero K I`. -/
noncomputable def IsPommaretBasis.annihilatorXZeroBasis
    {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hH : (ascDegRevLex (m + 1)).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex (m + 1)).degree h).degree) :
    Module.Basis (H.filter (fun h ↦ 0 < (ascDegRevLex (m + 1)).degree h 0)) K
      (annihilatorXZero K I) := by
  classical
  set mo := ascDegRevLex (m + 1)
  set H₀ := H.filter (fun h ↦ 0 < mo.degree h 0)
  have hH₀_pos : ∀ h ∈ H₀, ∀ α ∈ h.support, 0 < α 0 := fun h hh ↦
    (X_zero_dvd_of_ascDegRevLex_degree_pos (hH_hom h (Finset.mem_filter.mp hh).1)
      (hH.1 h (Finset.mem_filter.mp hh).1).2 (Finset.mem_filter.mp hh).2).1
  let v : H₀ → annihilatorXZero K I := fun h ↦
    ⟨Ideal.Quotient.mk I (divXZero h.1), by
      rw [mem_annihilatorXZero_iff, ← map_mul, X_zero_mul_divXZero (hH₀_pos h.1 h.2)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hH.1 h.1 (Finset.mem_filter.mp h.2).1).1⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro c hc h₀
    set f : MvPolynomial (Fin (m + 1)) K := ∑ h : H₀, C (c h) * divXZero h.1
    have hfI : f ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hval := congr_arg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, v,
        smul_mk_eq] at hval
      simpa [f, map_sum] using hval
    obtain ⟨r, ⟨hrsum, hrsupp⟩, _⟩ := hH.existsUnique_involutive_representation hfI
    have hXf_eq1 :
        X (0 : Fin (m + 1)) * f = ∑ h ∈ H.attach, (X (0 : Fin (m + 1)) * r h) * h.1 := by
      conv_lhs => rw [hrsum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
    have hXf_eq2 : X (0 : Fin (m + 1)) * f =
        ∑ h ∈ H.attach, (if hh : h.1 ∈ H₀ then C (c ⟨h.1, hh⟩) else 0) * h.1 := by
      rw [Finset.mul_sum]; exact sum_H0_mul_eq H₀ (Finset.filter_subset _ _) hH₀_pos c
    have hsupp2 : ∀ (h : H) (γ : Fin (m + 1) →₀ ℕ),
        γ ∈ (if hh : h.1 ∈ H₀ then C (c ⟨h.1, hh⟩) else 0).support →
        ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin (m + 1)),
          i ∈ γ.support → i ≤ Finsupp.minClass _ hne := by
      intro h γ hγ _ i hi
      split_ifs at hγ with hh
      · rw [C_apply] at hγ
        have hγ0 : γ = 0 := Finset.mem_singleton.mp (support_monomial_subset hγ)
        simp [hγ0] at hi
      · simp at hγ
    have hqeq := (hH.existsUnique_involutive_representation (I.mul_mem_left _ hfI)).unique
      ⟨hXf_eq1, support_X_zero_mul_involutive hrsupp⟩ ⟨hXf_eq2, hsupp2⟩
    have hh₀_eq := congr_fun hqeq ⟨h₀.1, (Finset.mem_filter.mp h₀.2).1⟩
    simp only [h₀.2, ↓reduceDIte] at hh₀_eq
    have hev := congr_arg (evalZeroAlgHom K m) hh₀_eq
    rw [map_mul, evalZeroAlgHom_X_zero, zero_mul, evalZeroAlgHom_C] at hev
    exact C_injective (Fin m) K (by simpa using hev.symm)
  · rw [top_le_iff, eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hXfI : X (0 : Fin (m + 1)) * f ∈ I := by
      rwa [mem_annihilatorXZero_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hx
    obtain ⟨q, ⟨hqsum, hqsupp⟩, _⟩ := hH.existsUnique_involutive_representation hXfI
    let Hpos := H.filter (fun h ↦ ∀ hne : mo.degree h ≠ 0, 0 < Finsupp.minClass _ hne)
    obtain ⟨hinj_ev, hHpos_pb, _⟩ := hH.evalZeroAlgHom_map hH_hom
    have hH₀_kill : ∀ h ∈ H, h ∉ Hpos → evalZeroAlgHom K m h = 0 := fun h hhH hnot ↦ by
      have hpos0 : 0 < mo.degree h 0 := by
        by_contra h0; apply hnot
        refine Finset.mem_filter.mpr ⟨hhH, fun hne ↦ Fin.pos_iff_ne_zero.mpr fun hmin0 ↦ ?_⟩
        have := Finsupp.apply_minClass_pos (mo.degree h) hne; rw [hmin0] at this; omega
      obtain ⟨_, r, hr⟩ :=
        X_zero_dvd_of_ascDegRevLex_degree_pos (hH_hom h hhH) (hH.1 h hhH).2 hpos0
      rw [hr, map_mul, evalZeroAlgHom_X_zero, zero_mul]
    have hpos_div : ∀ h : H, h.1 ∈ Hpos → X (0 : Fin (m + 1)) ∣ q h := by
      let qev : (Hpos.image (evalZeroAlgHom K m)) → MvPolynomial (Fin m) K := fun g ↦
        evalZeroAlgHom K m (q ⟨(Finset.mem_image.mp g.2).choose,
          (Finset.mem_filter.mp (Finset.mem_image.mp g.2).choose_spec.1).1⟩)
      have hev_zero : ∑ g ∈ (Hpos.image (evalZeroAlgHom K m)).attach, qev g * g.1 = 0 := by
        have h0 : evalZeroAlgHom K m (X (0 : Fin (m + 1)) * f) = 0 := by
          rw [map_mul, evalZeroAlgHom_X_zero, zero_mul]
        rw [hqsum, map_sum] at h0; simp_rw [map_mul] at h0
        rw [← Finset.sum_filter_of_ne (p := fun h : H ↦ h.1 ∈ Hpos) fun h _ hne ↦ by
          by_contra hnot; exact hne (by rw [hH₀_kill h.1 h.2 hnot, mul_zero])] at h0
        rw [← h0]
        refine Finset.sum_bij (fun g _ ↦ ⟨(Finset.mem_image.mp g.2).choose,
            (Finset.mem_filter.mp (Finset.mem_image.mp g.2).choose_spec.1).1⟩)
          (fun g _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
            (Finset.mem_image.mp g.2).choose_spec.1⟩)
          (fun g₁ _ g₂ _ heq ↦ Subtype.ext <| by
            have hch : (Finset.mem_image.mp g₁.2).choose = (Finset.mem_image.mp g₂.2).choose :=
              congr_arg Subtype.val heq
            rw [← (Finset.mem_image.mp g₁.2).choose_spec.2,
              ← (Finset.mem_image.mp g₂.2).choose_spec.2, hch])
          (fun h hh ↦ let hhpos := (Finset.mem_filter.mp hh).2
            let g : Hpos.image (evalZeroAlgHom K m) :=
              ⟨evalZeroAlgHom K m h.1, Finset.mem_image_of_mem _ hhpos⟩
            ⟨g, Finset.mem_attach _ g, Subtype.ext (hinj_ev (Finset.mem_image.mp g.2).choose_spec.1
              hhpos (Finset.mem_image.mp g.2).choose_spec.2)⟩)
          (fun g _ ↦ by
            dsimp only [qev]; congr 1; exact (Finset.mem_image.mp g.2).choose_spec.2.symm)
      have hsupp_ev : ∀ (g : Hpos.image (evalZeroAlgHom K m)) (γ : Fin m →₀ ℕ),
          γ ∈ (qev g).support →
          ∀ (hne : (ascDegRevLex m).degree g.1 ≠ 0) (i : Fin m),
            i ∈ γ.support → i ≤ Finsupp.minClass _ hne := by
        intro g γ hγ hne i hi
        set h := (Finset.mem_image.mp g.2).choose
        have hhpos : h ∈ Hpos := (Finset.mem_image.mp g.2).choose_spec.1
        have hhH : h ∈ H := (Finset.mem_filter.mp hhpos).1
        have hgev : evalZeroAlgHom K m h = g.1 := (Finset.mem_image.mp g.2).choose_spec.2
        dsimp only [qev] at hγ
        rw [mem_support_iff, coeff_evalZeroAlgHom] at hγ
        have hdeg_map : ((ascDegRevLex m).degree g.1).mapDomain Fin.succ = mo.degree h :=
          hgev ▸ (evalZeroAlgHom_degree_mapDomain_succ (hH.1 h hhH).2 (by
            by_cases h0 : mo.degree h = 0
            · rw [h0]; rfl
            · exact Finsupp.apply_eq_zero_of_lt_minClass h0
                ((Finset.mem_filter.mp hhpos).2 h0))).2
        have hhne : mo.degree h ≠ 0 := fun h0 ↦ hne <|
          (Finsupp.mapDomain_injective (Fin.succ_injective m))
            (by rw [hdeg_map, h0, Finsupp.mapDomain_zero])
        have hmin_eq : Finsupp.minClass (mo.degree h) hhne =
            (Finsupp.minClass ((ascDegRevLex m).degree g.1) hne).succ := by
          have h1 := minClass_mapDomain_succ hne (hdeg_map.symm ▸ hhne)
          simpa [hdeg_map] using h1
        have hisucc : i.succ ∈ (γ.mapDomain Fin.succ).support := by
          rw [Finsupp.mem_support_iff,
            Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)]
          exact Finsupp.mem_support_iff.mp hi
        have hle := hqsupp ⟨h, hhH⟩ _ (mem_support_iff.mpr hγ) hhne i.succ hisucc
        rw [hmin_eq] at hle; exact Fin.succ_le_succ_iff.mp hle
      have huniq0 : qev = fun _ ↦ 0 := (hHpos_pb.existsUnique_involutive_representation
        (zero_mem (I.map (evalZeroAlgHom K m).toRingHom))).unique
        ⟨hev_zero.symm, hsupp_ev⟩ ⟨by simp, fun _ _ hγ ↦ by simp at hγ⟩
      intro h hhpos
      let g : Hpos.image (evalZeroAlgHom K m) :=
        ⟨evalZeroAlgHom K m h.1, Finset.mem_image_of_mem _ hhpos⟩
      have hg_zero : qev g = 0 := congr_fun huniq0 g
      have hsub_eq : (⟨(Finset.mem_image.mp g.2).choose,
          (Finset.mem_filter.mp (Finset.mem_image.mp g.2).choose_spec.1).1⟩ : H) = h :=
        Subtype.ext (hinj_ev (Finset.mem_image.mp g.2).choose_spec.1 hhpos
          (Finset.mem_image.mp g.2).choose_spec.2)
      have hker : q h ∈ RingHom.ker (evalZeroAlgHom K m).toRingHom := by
        dsimp only [qev] at hg_zero; rwa [hsub_eq] at hg_zero
      rwa [ker_evalZeroAlgHom, Ideal.mem_span_singleton] at hker
    have hH₀_div : ∀ h : H, h.1 ∈ H₀ → X (0 : Fin (m + 1)) ∣ (q h - C ((q h).coeff 0)) := by
      intro h hh₀
      have hmem_ker : q h - C ((q h).coeff 0) ∈ RingHom.ker (evalZeroAlgHom K m).toRingHom := by
        change evalZeroAlgHom K m (q h - C ((q h).coeff 0)) = 0
        rw [map_sub, evalZeroAlgHom_C]
        ext β; rw [coeff_sub, coeff_evalZeroAlgHom, coeff_C, AddMonoidAlgebra.coeff_zero]
        by_cases hβ0 : β = 0
        · subst hβ0; simp
        · rw [ite_eq_right (Ne.symm hβ0), sub_zero]; by_contra hne
          obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hβ0
          have hne_deg : mo.degree h.1 ≠ 0 := fun h0 ↦ by
            have := (Finset.mem_filter.mp hh₀).2; simp [h0] at this
          have hmin0 : Finsupp.minClass (mo.degree h.1) hne_deg = 0 :=
            (Finsupp.minClass_eq_iff hne_deg).mpr
              ⟨Nat.pos_iff_ne_zero.mp (Finset.mem_filter.mp hh₀).2,
                fun _ hi ↦ absurd hi (Fin.not_lt_zero _)⟩
          have hj_supp : j.succ ∈ (β.mapDomain Fin.succ).support := by
            rw [Finsupp.mem_support_iff,
              Finsupp.mapDomain_apply_of_injective (Fin.succ_injective m)]
            exact Finsupp.mem_support_iff.mp hj
          have hle := hqsupp h _ (mem_support_iff.mpr hne) hne_deg j.succ hj_supp
          rw [hmin0] at hle; exact Fin.succ_ne_zero j (Fin.le_zero_iff.mp hle)
      rwa [ker_evalZeroAlgHom, Ideal.mem_span_singleton] at hmem_ker
    have hquot : ∀ h : H, ∃ r : MvPolynomial (Fin (m + 1)) K,
        q h - (if h.1 ∈ H₀ then C ((q h).coeff 0) else 0) = X (0 : Fin (m + 1)) * r := fun h ↦ by
      by_cases hh₀ : h.1 ∈ H₀
      · rw [ite_eq_left hh₀]; exact hH₀_div h hh₀
      · rw [ite_eq_right hh₀, sub_zero]
        exact hpos_div h (Finset.mem_filter.mpr ⟨h.2, fun hne ↦ Fin.pos_iff_ne_zero.mpr fun h0 ↦
          hh₀ (Finset.mem_filter.mpr ⟨h.2, h0 ▸ Finsupp.apply_minClass_pos _ hne⟩)⟩)
    choose r hr using hquot
    let c₀ : H₀ → K := fun h ↦ (q ⟨h.1, (Finset.mem_filter.mp h.2).1⟩).coeff 0
    have hX_eq : X (0 : Fin (m + 1)) * (f - ∑ h : H₀, C (c₀ h) * divXZero h.1) =
        X (0 : Fin (m + 1)) * (∑ h ∈ H.attach, r h * h.1) := by
      rw [mul_sub, hqsum, Finset.mul_sum, Finset.mul_sum,
        sum_H0_mul_eq H₀ (Finset.filter_subset _ _) hH₀_pos c₀, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      have hif :
          (if hh : h.1 ∈ H₀ then (C (c₀ ⟨h.1, hh⟩) : MvPolynomial (Fin (m + 1)) K) else 0) =
            (if h.1 ∈ H₀ then C ((q h).coeff 0) else 0) := by
        split_ifs with hh <;> rfl
      rw [hif, ← sub_mul, hr h, mul_assoc]
    have hf_subI : f - ∑ h : H₀, C (c₀ h) * divXZero h.1 ∈ I := by
      rw [mul_left_cancel₀ (X_ne_zero (R := K) (0 : Fin (m + 1))) hX_eq]
      exact I.sum_mem fun h _ ↦ I.mul_mem_left _ (hH.1 h.1 h.2).1
    have hrep : (⟨Ideal.Quotient.mk I f, hx⟩ : annihilatorXZero K I) = ∑ h : H₀, c₀ h • v h := by
      apply Subtype.ext
      have h0 : Ideal.Quotient.mk I (f - ∑ h : H₀, C (c₀ h) * divXZero h.1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hf_subI
      rw [map_sub, sub_eq_zero, map_sum] at h0
      simp only [Submodule.coe_sum, Submodule.coe_smul, v, smul_mk_eq]
      exact h0
    rw [hrep]
    exact Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

@[simp]
lemma IsPommaretBasis.annihilatorXZeroBasis_apply
    {H : Finset (MvPolynomial (Fin (m + 1)) K)} {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hH : (ascDegRevLex (m + 1)).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex (m + 1)).degree h).degree)
    (h : H.filter (fun h ↦ 0 < (ascDegRevLex (m + 1)).degree h 0)) :
    (hH.annihilatorXZeroBasis hH_hom h : MvPolynomial (Fin (m + 1)) K ⧸ I) =
      Ideal.Quotient.mk I (divXZero h.1) := by
  simp [IsPommaretBasis.annihilatorXZeroBasis]

/-- **Graded annihilator dimension via Pommaret basis.** For a homogeneous ideal `I` of
`K[Fin (m + 1)]` with homogeneous Pommaret basis `H` w.r.t. `ascDegRevLex (m + 1)`, the
degree-`j` homogeneous part of `annihilatorXZero K I` has `K`-dimension equal to the number of
elements `h ∈ H` with `0 < deg h 0` and `h.totalDegree = j + 1`. -/
theorem IsPommaretBasis.finrank_annihilator_X_zero_homogeneous
    {H : Finset (MvPolynomial (Fin (m + 1)) K)}
    {I : Ideal (MvPolynomial (Fin (m + 1)) K)}
    (hH : (ascDegRevLex (m + 1)).IsPommaretBasis H I)
    (hH_hom : ∀ h ∈ H, h.IsHomogeneous ((ascDegRevLex (m + 1)).degree h).degree)
    (j : ℕ) :
    let Vj : Submodule K (MvPolynomial (Fin (m + 1)) K ⧸ I) :=
      annihilatorXZero K I ⊓
        (homogeneousSubmodule (Fin (m + 1)) K j).map (Ideal.Quotient.mkₐ K I).toLinearMap
    Module.finrank K Vj =
      (H.filter (fun h ↦
        0 < (ascDegRevLex (m + 1)).degree h 0 ∧ h.totalDegree = j + 1)).card := by
  classical
  intro Vj
  set mo := ascDegRevLex (m + 1)
  set H₀ := H.filter (fun h ↦ 0 < mo.degree h 0)
  set H₀j := H.filter (fun h ↦ 0 < mo.degree h 0 ∧ h.totalDegree = j + 1)
  have hH₀_pos : ∀ h ∈ H₀, ∀ α ∈ h.support, 0 < α 0 := fun h hh ↦
    (X_zero_dvd_of_ascDegRevLex_degree_pos (hH_hom h (Finset.mem_filter.mp hh).1)
      (hH.1 h (Finset.mem_filter.mp hh).1).2 (Finset.mem_filter.mp hh).2).1
  have htot : ∀ h ∈ H, h.totalDegree = (mo.degree h).degree := fun h _ ↦
    (isDegreeCompatible_ascDegRevLex (m + 1)).totalDegree_eq_degree h
  let b := hH.annihilatorXZeroBasis hH_hom
  have hb_apply : ∀ h : H₀,
      (b h : MvPolynomial (Fin (m + 1)) K ⧸ I) = Ideal.Quotient.mk I (divXZero h.1) :=
    fun h ↦ hH.annihilatorXZeroBasis_apply hH_hom h
  let v : H₀j → Vj := fun h ↦
    have hhH : h.1 ∈ H := (Finset.mem_filter.mp h.2).1
    have hh₀ : h.1 ∈ H₀ := Finset.mem_filter.mpr ⟨hhH, (Finset.mem_filter.mp h.2).2.1⟩
    have hdeg : (mo.degree h.1).degree = j + 1 := by
      rw [← htot h.1 hhH]; exact (Finset.mem_filter.mp h.2).2.2
    ⟨Ideal.Quotient.mk I (divXZero h.1),
      ⟨(mem_annihilatorXZero_iff (K := K)).mpr (by
          rw [← map_mul, X_zero_mul_divXZero (hH₀_pos h.1 hh₀)]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (hH.1 h.1 hhH).1),
        ⟨divXZero h.1, by
          have h1 := isHomogeneous_divXZero (hdeg ▸ hH_hom h.1 hhH) (hH₀_pos h.1 hh₀)
          rw [Nat.add_sub_cancel] at h1; exact h1, rfl⟩⟩⟩
  have hbj : Module.Basis H₀j K Vj := Module.Basis.mk (v := v)
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc h₀
      let c' : H₀ → K := fun h ↦ if hh : h.1 ∈ H₀j then c ⟨h.1, hh⟩ else 0
      have hc' : ∑ h : H₀, c' h • b h = 0 := by
        apply Subtype.ext
        have hval := congr_arg Subtype.val hc
        simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero] at hval ⊢
        rw [← Finset.sum_filter_of_ne (p := fun h : H₀ ↦ h.1 ∈ H₀j) fun h _ hne ↦ by
          by_contra hnot; exact hne (by simp [c', hnot])]
        calc ∑ h ∈ (Finset.univ : Finset H₀).filter (fun h : H₀ ↦ h.1 ∈ H₀j),
              c' h • (b h : MvPolynomial (Fin (m + 1)) K ⧸ I)
            = ∑ h : H₀j, c h • (v h : MvPolynomial (Fin (m + 1)) K ⧸ I) :=
              Finset.sum_bij (fun h hh ↦ ⟨h.1, (Finset.mem_filter.mp hh).2⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ hab ↦ Subtype.ext
                  (by simpa using congr_arg (fun x : H₀j ↦ x.1) hab))
                (fun a _ ↦ ⟨⟨a.1, Finset.mem_filter.mpr
                  ⟨(Finset.mem_filter.mp a.2).1, (Finset.mem_filter.mp a.2).2.1⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
                (fun a ha ↦ by
                  simp only [c', (Finset.mem_filter.mp ha).2, ↓reduceDIte, hb_apply]; rfl)
          _ = 0 := hval
      have h0 := (Fintype.linearIndependent_iff.mp b.linearIndependent) c' hc'
        ⟨h₀.1, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp h₀.2).1, (Finset.mem_filter.mp h₀.2).2.1⟩⟩
      simpa [c', h₀.2] using h0)
    (by
      rw [top_le_iff, eq_top_iff]
      rintro ⟨x, hxann, f, hf_hom, rfl⟩ _
      have hxann' : Ideal.Quotient.mk I f ∈ annihilatorXZero K I := hxann
      have hXfI : X (0 : Fin (m + 1)) * f ∈ I := by
        rwa [mem_annihilatorXZero_iff, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hxann'
      have hXf_hom : (X (0 : Fin (m + 1)) * f).IsHomogeneous (j + 1) := by
        rw [add_comm j 1]; exact (isHomogeneous_X K 0).mul hf_hom
      obtain ⟨q, ⟨hqsum, hqsupp⟩, _⟩ := hH.existsUnique_involutive_representation hXfI
      have hqhom := hH.isHomogeneous_involutive_coeff hH_hom hXfI hXf_hom hqsum hqsupp
      have hcoeff_deg : ∀ h : H₀,
          (q ⟨h.1, (Finset.mem_filter.mp h.2).1⟩).coeff 0 ≠ 0 → h.1 ∈ H₀j := fun h hne ↦ by
        have hhH := (Finset.mem_filter.mp h.2).1
        have hspec := hqhom ⟨h.1, hhH⟩
        have hle : (mo.degree h.1).degree ≤ j + 1 := by
          by_contra hlt; exact hne (by rw [hspec.1 (lt_of_not_ge hlt)]; simp)
        have h0deg := (hspec.2 hle) hne
        rw [map_zero] at h0deg
        refine Finset.mem_filter.mpr ⟨hhH, (Finset.mem_filter.mp h.2).2, ?_⟩
        rw [htot h.1 hhH]; dsimp only at h0deg hle; omega
      have hrep := b.sum_repr ⟨Ideal.Quotient.mk I f, hxann'⟩
      set c : H₀ → K := fun h ↦ b.repr ⟨Ideal.Quotient.mk I f, hxann'⟩ h
      have hf_subI : f - ∑ h : H₀, C (c h) * divXZero h.1 ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum]
        have hv := congr_arg Subtype.val hrep.symm
        simp only [Submodule.coe_sum, Submodule.coe_smul, hb_apply, smul_mk_eq] at hv
        exact hv
      obtain ⟨r, ⟨hrsum, hrsupp⟩, _⟩ := hH.existsUnique_involutive_representation hf_subI
      have hXf_alt : X (0 : Fin (m + 1)) * f =
          ∑ h ∈ H.attach, (X (0 : Fin (m + 1)) * r h +
            if hh : h.1 ∈ H₀ then C (c ⟨h.1, hh⟩) else 0) * h.1 := by
        have h1 : X (0 : Fin (m + 1)) * (f - ∑ h : H₀, C (c h) * divXZero h.1) =
            ∑ h ∈ H.attach, (X (0 : Fin (m + 1)) * r h) * h.1 := by
          conv_lhs => rw [hrsum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
        have h2 := sum_H0_mul_eq H₀ (Finset.filter_subset _ _) hH₀_pos c
        have h3 : X (0 : Fin (m + 1)) * f =
            X (0 : Fin (m + 1)) * (f - ∑ h : H₀, C (c h) * divXZero h.1) +
              ∑ h : H₀, X (0 : Fin (m + 1)) * (C (c h) * divXZero h.1) := by
          rw [mul_sub, Finset.mul_sum, sub_add_cancel]
        rw [h3, h1, h2, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (add_mul _ _ _).symm
      have hsupp_alt : ∀ (h : H) (γ : Fin (m + 1) →₀ ℕ),
          γ ∈ (X (0 : Fin (m + 1)) * r h +
            if hh : h.1 ∈ H₀ then C (c ⟨h.1, hh⟩) else 0).support →
          ∀ (hne : mo.degree h.1 ≠ 0) (i : Fin (m + 1)),
            i ∈ γ.support → i ≤ Finsupp.minClass _ hne := by
        intro h γ hγ hne i hi
        rcases Finset.mem_union.mp (support_add hγ) with h1 | h2
        · exact support_X_zero_mul_involutive hrsupp h γ h1 hne i hi
        · split_ifs at h2 with hh
          · rw [C_apply] at h2
            simp [Finset.mem_singleton.mp (support_monomial_subset h2)] at hi
          · simp at h2
      have hqeq := (hH.existsUnique_involutive_representation hXfI).unique
        ⟨hqsum, hqsupp⟩ ⟨hXf_alt, hsupp_alt⟩
      have hc_eq : ∀ h : H₀, c h = (q ⟨h.1, (Finset.mem_filter.mp h.2).1⟩).coeff 0 := fun h ↦ by
        have h0 := congr_arg (lcoeff K (0 : Fin (m + 1) →₀ ℕ))
          (congr_fun hqeq ⟨h.1, (Finset.mem_filter.mp h.2).1⟩)
        have hnotle : ¬ (Finsupp.single (0 : Fin (m + 1)) 1 ≤ (0 : Fin (m + 1) →₀ ℕ)) :=
          fun hle ↦ by have := hle 0; simp at this
        simp only [h.2, ↓reduceDIte, map_add, lcoeff_apply, X, coeff_monomial_mul',
          ite_eq_right hnotle, coeff_C, ↓reduceIte, zero_add] at h0
        exact h0.symm
      have hmem_span : (⟨(Ideal.Quotient.mkₐ K I).toLinearMap f, hxann, f, hf_hom, rfl⟩ : Vj) =
          ∑ h : H₀j, c ⟨h.1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp h.2).1, (Finset.mem_filter.mp h.2).2.1⟩⟩ • v h := by
        apply Subtype.ext
        have hval := congr_arg Subtype.val hrep.symm
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hval ⊢
        change Ideal.Quotient.mk I f = _
        rw [hval, ← Finset.sum_filter_of_ne (p := fun h : H₀ ↦ h.1 ∈ H₀j) fun h _ hne ↦
          hcoeff_deg h (by rw [← hc_eq h]; exact fun h0 ↦ hne (by simp [c, h0]))]
        exact Finset.sum_bij (fun h hh ↦ ⟨h.1, (Finset.mem_filter.mp hh).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ hab ↦ Subtype.ext
            (by simpa using congr_arg (fun x : H₀j ↦ x.1) hab))
          (fun a _ ↦ ⟨⟨a.1, Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp a.2).1, (Finset.mem_filter.mp a.2).2.1⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩)
          (fun a ha ↦ by dsimp only [c, v]; rw [hb_apply])
      rw [hmem_span]
      exact Submodule.sum_mem _ fun h _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩))
  rw [Module.finrank_eq_card_basis hbj, Fintype.card_coe]

end InvolutiveAndXZero

end

end MonomialOrder
