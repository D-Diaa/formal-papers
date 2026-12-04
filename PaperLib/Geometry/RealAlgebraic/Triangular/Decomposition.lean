module

public import PaperLib.Geometry.RealAlgebraic.Triangular.Specialization

import PaperLib.RingTheory.MvPolynomial.TriangularChain.Decomposition
import PaperLib.RingTheory.Nullstellensatz.Rabinowitsch
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.ModelTheory.Order

/-!
# Semi-Algebraic Triangular Decomposition into Regular Semi-Algebraic Systems

This module proves the real semi-algebraic triangular decomposition theorems of
Chen–Davenport–May–Moreno Maza–Xia–Xiao (`CDMMXX13`):

1. Every conjunctive semi-algebraic presentation `𝔖 : SemialgebraicPresentation n ℚ` decomposes
   as a finite union of pre-regular semi-algebraic systems
   (`SemialgebraicPresentation.exists_preRegularSAS_decomp`, corresponding to Lemma 1).
2. Every nonempty pre-regular semi-algebraic system `S : PreRegularSAS n ℚ` has open free-variable
   projection and converts to a single equivalent regular semi-algebraic system `R : RegularSAS n`
   (`PreRegularSAS.exists_regularSAS_eq`, corresponding to Lemma 3) via quantifier elimination over
   `ℚ` (`RealPolyFormula.exists_realPolyFormula_rat_of_firstOrder`) and iterated one-dimensional
   intermediate-value neighborhoods.
3. Every `SemialgebraicPresentation n ℚ`, quantifier-free `RealPolyFormula n ℚ`, and coordinate drop
   projection decomposes into a finite union of regular semi-algebraic systems
   (`SemialgebraicPresentation.exists_regularSAS_decomp`,
   `RealPolyFormula.exists_regularSAS_decomp`,
   `SemialgebraicPresentation.exists_regularSAS_decomp_proj_drop`, corresponding to Theorem 2).

## Main declarations

- `PaperLib.MvPolynomial.SemialgebraicPresentation.exists_preRegularSAS_decomp`: finite PRSAS
  decomposition of any rational conjunctive semi-algebraic presentation (Lemma 1).
- `PaperLib.MvPolynomial.PreRegularSAS.isOpen_projFree_zeroSet`,
  `PaperLib.MvPolynomial.PreRegularSAS.exists_regularSAS_eq`,
  `PaperLib.MvPolynomial.PreRegularSAS.zeroSet_eq_empty_or_exists_regularSAS`: openness of
  free-variable projections and exact conversion of nonempty PRSASs into RSASs (Lemma 3).
- `PaperLib.MvPolynomial.SemialgebraicPresentation.exists_regularSAS_decomp`,
  `PaperLib.MvPolynomial.SemialgebraicPresentation.nonempty_zeroSet_iff_nonempty_regularSAS`,
  `PaperLib.MvPolynomial.RealPolyFormula.exists_regularSAS_decomp`,
  `PaperLib.MvPolynomial.SemialgebraicPresentation.exists_regularSAS_decomp_proj_drop`: full RSAS
  triangular decomposition, nonemptiness criterion, quantifier-free formula decomposition, and
  coordinate-projection RSAS decomposition (Theorem 2).
-/

public section

noncomputable section

open FirstOrder FirstOrder.Language MvPolynomial Set TauCeti

namespace PaperLib.MvPolynomial

/-! ### 1. Decomposition into Pre-Regular Semi-Algebraic Systems (Lemma 1) -/

section Lemma1

private lemma zeroLocus_sup_real_eq {n : ℕ} (I J : Ideal (MvPolynomial (Fin n) ℚ)) :
    zeroLocus ℝ (I ⊔ J) = zeroLocus ℝ I ∩ zeroLocus ℝ J := by
  ext x
  constructor
  · intro hx
    exact ⟨fun g hg ↦ hx g (Ideal.mem_sup_left hg), fun g hg ↦ hx g (Ideal.mem_sup_right hg)⟩
  · rintro ⟨hxI, hxJ⟩ g hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hg
    simp [hxI a ha, hxJ b hb]

private lemma zeroLocus_sInf_finset_real {n : ℕ} (S : Finset (Ideal (MvPolynomial (Fin n) ℚ))) :
    zeroLocus ℝ (sInf (S : Set (Ideal (MvPolynomial (Fin n) ℚ)))) =
      ⋃ P ∈ S, zeroLocus ℝ P := by
  classical
  ext x
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · intro hx
    by_contra hcon
    push Not at hcon
    have hmem : ∀ P : {P // P ∈ S}, ∃ f ∈ P.1, aeval x f ≠ (0 : ℝ) := by
      rintro ⟨P, hP⟩
      by_contra hall
      push Not at hall
      exact hcon P hP fun f hf ↦ hall f hf
    choose f hfP hfx using hmem
    let g : MvPolynomial (Fin n) ℚ := ∏ P ∈ S.attach, f P
    have hg_mem : g ∈ sInf (S : Set (Ideal (MvPolynomial (Fin n) ℚ))) := by
      rw [Ideal.mem_sInf]
      intro P hP
      have hdvd : f ⟨P, hP⟩ ∣ g := Finset.dvd_prod_of_mem f (Finset.mem_attach S ⟨P, hP⟩)
      obtain ⟨r, hr⟩ := hdvd
      change g ∈ P
      rw [hr]
      exact Ideal.mul_mem_right _ _ (hfP ⟨P, hP⟩)
    have hgx : aeval (R := ℚ) x g = (0 : ℝ) := hx g hg_mem
    rw [map_prod, Finset.prod_eq_zero_iff] at hgx
    obtain ⟨P, -, hP0⟩ := hgx
    exact hfx P hP0
  · rintro ⟨P, hP, hxP⟩
    exact zeroLocus_anti_mono (sInf_le hP) hxP

private lemma initProd_ne_zero_of_borderPoly_ne_zero {n : ℕ}
    {T P : Finset (MvPolynomial (Fin n) ℚ)} (hT : IsTriangularSet T) {x : Fin n → ℝ}
    (hxT : ∀ t ∈ T, aeval x t = (0 : ℝ))
    (hbp : aeval x (borderPoly T P) ≠ (0 : ℝ)) :
    aeval x (initProd T) ≠ (0 : ℝ) := by
  have hprod : aeval x (borderProd T P) ≠ (0 : ℝ) :=
    (aeval_borderPoly_ne_zero_iff_borderProd T P x).mp hbp
  rw [borderProd_def, map_mul, map_prod, map_prod] at hprod
  have hmd_ne : ∀ t ∈ T, aeval x (iteratedResultant (mainDeriv t) T) ≠ (0 : ℝ) :=
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hprod)
  rw [initProd_def, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun t ht ↦ ?_
  intro hinit0
  have hmem := iteratedResultant_mainDeriv_mem_ideal_span_insert_init (k := ℚ) hT ht
  have hker : Ideal.span (insert (init t) (T : Set (MvPolynomial (Fin n) ℚ))) ≤
      RingHom.ker (aeval (R := ℚ) x) := by
    refine Ideal.span_le.mpr fun q hq ↦ ?_
    rcases Set.mem_insert_iff.mp hq with rfl | hqT
    · exact hinit0
    · exact hxT q (Finset.mem_coe.mp hqT)
  exact hmd_ne t ht (hker hmem)

private lemma exists_preRegularSAS_ideal_pos {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℚ)) :
    ∀ I : Ideal (MvPolynomial (Fin n) ℚ),
      ∃ Ps : Finset (PreRegularSAS n ℚ),
        (zeroLocus ℝ I ∩ {x : Fin n → ℝ | ∀ p ∈ P, (0 : ℝ) < aeval x p}) =
          ⋃ S ∈ Ps, S.zeroSet := by
  classical
  by_contra hnot
  obtain ⟨I₀, hI₀⟩ := not_forall.mp hnot
  let Bad : Set (Ideal (MvPolynomial (Fin n) ℚ)) :=
    {I | ¬ ∃ Ps : Finset (PreRegularSAS n ℚ),
      (zeroLocus ℝ I ∩ {x : Fin n → ℝ | ∀ p ∈ P, (0 : ℝ) < aeval x p}) =
        ⋃ S ∈ Ps, S.zeroSet}
  obtain ⟨(I : Ideal (MvPolynomial (Fin n) ℚ)), hI_bad, hI_max⟩ :=
    set_has_maximal_iff_noetherian.mpr inferInstance Bad ⟨I₀, hI₀⟩
  by_cases htop : I = ⊤
  · subst htop
    apply hI_bad
    refine ⟨∅, ?_⟩
    ext x
    simp
  · have hfin : I.minimalPrimes.Finite :=
      Ideal.finite_minimalPrimes_of_isNoetherianRing (MvPolynomial (Fin n) ℚ) I
    let M : Finset (Ideal (MvPolynomial (Fin n) ℚ)) := hfin.toFinset
    have hM_coe : (M : Set (Ideal (MvPolynomial (Fin n) ℚ))) = I.minimalPrimes := hfin.coe_toFinset
    have hM_cov : ∀ Q : {Q // Q ∈ M},
        ∃ Ps : Finset (PreRegularSAS n ℚ),
          (zeroLocus ℝ Q.1 ∩ {x : Fin n → ℝ | ∀ p ∈ P, (0 : ℝ) < aeval x p}) =
            ⋃ S ∈ Ps, S.zeroSet := by
      rintro ⟨Q, hQM⟩
      have hQ_min : Q ∈ I.minimalPrimes := hM_coe ▸ hQM
      have hQ_prime : Q.IsPrime := hQ_min.1.1
      have hIQ : I ≤ Q := hQ_min.1.2
      by_cases hexP : ∃ p ∈ P, p ∈ Q
      · obtain ⟨p, hpP, hpQ⟩ := hexP
        refine ⟨∅, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.notMem_empty]
        refine iff_of_false (fun ⟨hxQ, hpos⟩ ↦ ?_) (fun ⟨_, h, _⟩ ↦ h)
        have hp0 : aeval (R := ℚ) x p = (0 : ℝ) := hxQ p hpQ
        have hlt := hpos p hpP
        linarith
      · push Not at hexP
        obtain ⟨T, hT_sq, hT_sat⟩ := exists_isSquarefreeChain_satIdeal_eq_of_isPrime hQ_prime
        have hsat_prime : (satIdeal T).IsPrime := hT_sat ▸ hQ_prime
        have hsys : IsSquarefreeRegularSystem T P :=
          isSquarefreeRegularSystem_iff.mpr
            ⟨hT_sq, isRegularSystem_iff.mpr ⟨hT_sq.isRegularChain, fun p hp ↦
              (PaperLib.Ideal.IsPrime.isRegularMod_iff (hI := hsat_prime)).mpr
                (hT_sat ▸ hexP p hp)⟩⟩
        let bp := borderPoly T P
        have hbp_ne : bp ≠ 0 := IsSquarefreeRegularSystem.borderPoly_ne_zero hsys
        have hbp_vars : bp.vars ⊆ freeVars T :=
          IsSquarefreeRegularSystem.vars_borderPoly_subset_freeVars hsys
        have hbp_notQ : bp ∉ Q := by
          rw [← hT_sat]
          refine notMem_satIdeal_of_vars_disjoint_mvar hT_sq.isRegularChain hbp_ne ?_
          intro t ht v htv hmem
          exact (mem_freeVars_iff.mp (hbp_vars hmem)) (mem_algVars_iff.mpr ⟨t, ht, htv⟩)
        let S : PreRegularSAS n ℚ :=
          { chain := T
            ineqs := P
            guards := {bp}
            isSquarefreeRegularSystem := hsys
            guards_vars_subset := fun b hb ↦ by
              rw [Finset.mem_singleton.mp hb]; exact hbp_vars
            borderPoly_dvd_prod := by simp [bp] }
        let J := Q ⊔ Ideal.span {bp}
        have hIJ : I < J := lt_of_le_of_lt hIQ
          (lt_of_le_not_ge le_sup_left fun hle ↦
            hbp_notQ (hle (Ideal.mem_sup_right (Ideal.subset_span rfl))))
        have hJ_good : J ∉ Bad := fun hJ ↦ hI_max J hJ hIJ
        simp only [Bad, Set.mem_ofPred_eq, not_not] at hJ_good
        obtain ⟨Ps_J, hPs_J_eq⟩ := hJ_good
        refine ⟨insert S Ps_J, ?_⟩
        ext x
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_insert,
          exists_prop, exists_eq_or_imp]
        constructor
        · rintro ⟨hxQ, hxP⟩
          by_cases hbp_x : aeval (R := ℚ) x bp = (0 : ℝ)
          · right
            have hxJ : x ∈ zeroLocus ℝ J ∩ {y | ∀ p ∈ P, (0 : ℝ) < aeval y p} := by
              refine ⟨?_, hxP⟩
              rw [zeroLocus_sup_real_eq]
              refine ⟨hxQ, fun g hg ↦ ?_⟩
              obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hg
              simp [hbp_x]
            rw [hPs_J_eq, Set.mem_iUnion₂] at hxJ
            obtain ⟨S', hS', hxS'⟩ := hxJ
            exact ⟨S', hS', hxS'⟩
          · left
            rw [PreRegularSAS.mem_zeroSet_iff]
            refine ⟨fun b hb ↦ ?_, fun t ht ↦ ?_, hxP⟩
            · rw [Finset.mem_singleton.mp hb]; exact hbp_x
            · exact hxQ t (hT_sat ▸ span_le_satIdeal T (Ideal.subset_span ht))
        · rintro (hxS | ⟨S', hS', hxS'⟩)
          · rw [PreRegularSAS.mem_zeroSet_iff] at hxS
            have hx_bp : aeval (R := ℚ) x bp ≠ (0 : ℝ) :=
              hxS.1 bp (Finset.mem_singleton_self bp)
            have hx_init : aeval (R := ℚ) x (initProd T) ≠ (0 : ℝ) :=
              initProd_ne_zero_of_borderPoly_ne_zero hT_sq.isTriangularSet hxS.2.1 hx_bp
            have hxW : x ∈ quasiComponent ℝ T :=
              mem_quasiComponent_iff.mpr ⟨hxS.2.1, hx_init⟩
            exact ⟨hT_sat ▸ quasiComponent_subset_zeroLocus_satIdeal T hxW, hxS.2.2⟩
          · have hxJ : x ∈ zeroLocus ℝ J ∩ {y | ∀ p ∈ P, (0 : ℝ) < aeval y p} :=
              hPs_J_eq ▸ Set.mem_iUnion₂.mpr ⟨S', hS', hxS'⟩
            rw [zeroLocus_sup_real_eq] at hxJ
            exact ⟨hxJ.1.1, hxJ.2⟩
    choose Ps_Q hPs_Q_eq using hM_cov
    apply hI_bad
    refine ⟨M.attach.biUnion Ps_Q, ?_⟩
    have hrad : zeroLocus ℝ I = zeroLocus ℝ (sInf (M : Set (Ideal (MvPolynomial (Fin n) ℚ)))) := by
      rw [hM_coe, Ideal.sInf_minimalPrimes, zeroLocus_radical]
    rw [hrad, zeroLocus_sInf_finset_real]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_biUnion,
      Finset.mem_attach, true_and, exists_prop]
    constructor
    · rintro ⟨⟨Q, hQM, hxQ⟩, hxP⟩
      have hx_pair : x ∈ zeroLocus ℝ Q ∩ {y | ∀ p ∈ P, (0 : ℝ) < aeval y p} := ⟨hxQ, hxP⟩
      rw [hPs_Q_eq ⟨Q, hQM⟩, Set.mem_iUnion₂] at hx_pair
      obtain ⟨S, hS, hxS⟩ := hx_pair
      exact ⟨S, ⟨⟨Q, hQM⟩, hS⟩, hxS⟩
    · rintro ⟨S, ⟨Q, hS⟩, hxS⟩
      have hx_pair : x ∈ ⋃ S' ∈ Ps_Q Q, S'.zeroSet := Set.mem_iUnion₂.mpr ⟨S, hS, hxS⟩
      rw [← hPs_Q_eq Q] at hx_pair
      exact ⟨⟨Q.1, Q.2, hx_pair.1⟩, hx_pair.2⟩

private lemma exists_finset_eq_pos_of_nonneg {n : ℕ}
    (F N P : Finset (MvPolynomial (Fin n) ℚ)) :
    ∃ ℬ : Finset (Finset (MvPolynomial (Fin n) ℚ) × Finset (MvPolynomial (Fin n) ℚ)),
      {x : Fin n → ℝ | (∀ f ∈ F, aeval x f = (0 : ℝ)) ∧
        (∀ g ∈ N, (0 : ℝ) ≤ aeval x g) ∧ (∀ p ∈ P, (0 : ℝ) < aeval x p)} =
        ⋃ bp ∈ ℬ, {x : Fin n → ℝ | (∀ f ∈ bp.1, aeval x f = (0 : ℝ)) ∧
          (∀ p ∈ bp.2, (0 : ℝ) < aeval x p)} := by
  classical
  induction N using Finset.induction_on generalizing F P with
  | empty =>
    refine ⟨{(F, P)}, ?_⟩
    ext x
    simp
  | @insert g N' hg ih =>
    obtain ⟨ℬ₁, hℬ₁⟩ := ih (insert g F) P
    obtain ⟨ℬ₂, hℬ₂⟩ := ih F (insert g P)
    refine ⟨ℬ₁ ∪ ℬ₂, ?_⟩
    ext x
    simp only [Finset.mem_insert, forall_eq_or_imp, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_union, exists_prop]
    have hsplit : (0 : ℝ) ≤ aeval (R := ℚ) x g ↔
        aeval (R := ℚ) x g = 0 ∨ (0 : ℝ) < aeval (R := ℚ) x g :=
      le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    constructor
    · rintro ⟨hF, hgN, hP⟩
      rcases hsplit.mp hgN.1 with hg0 | hgpos
      · have hx₁ : x ∈ {y : Fin n → ℝ | (∀ f ∈ insert g F, aeval y f = (0 : ℝ)) ∧
            (∀ q ∈ N', (0 : ℝ) ≤ aeval y q) ∧ (∀ p ∈ P, (0 : ℝ) < aeval y p)} :=
          ⟨fun f hf ↦ (Finset.mem_insert.mp hf).elim (fun h ↦ h ▸ hg0) (hF f), hgN.2, hP⟩
        rw [hℬ₁, Set.mem_iUnion₂] at hx₁
        obtain ⟨bp, hbp, hxbp⟩ := hx₁
        exact ⟨bp, Or.inl hbp, hxbp⟩
      · have hx₂ : x ∈ {y : Fin n → ℝ | (∀ f ∈ F, aeval y f = (0 : ℝ)) ∧
            (∀ q ∈ N', (0 : ℝ) ≤ aeval y q) ∧ (∀ p ∈ insert g P, (0 : ℝ) < aeval y p)} :=
          ⟨hF, hgN.2, fun p hp ↦ (Finset.mem_insert.mp hp).elim (fun h ↦ h ▸ hgpos) (hP p)⟩
        rw [hℬ₂, Set.mem_iUnion₂] at hx₂
        obtain ⟨bp, hbp, hxbp⟩ := hx₂
        exact ⟨bp, Or.inr hbp, hxbp⟩
    · rintro ⟨bp, hbp | hbp, hxbp⟩
      · have hx₁ : x ∈ ⋃ bp' ∈ ℬ₁, {y : Fin n → ℝ | (∀ f ∈ bp'.1, aeval y f = (0 : ℝ)) ∧
            (∀ p ∈ bp'.2, (0 : ℝ) < aeval y p)} := Set.mem_iUnion₂.mpr ⟨bp, hbp, hxbp⟩
        rw [← hℬ₁] at hx₁
        exact ⟨fun f hf ↦ hx₁.1 f (Finset.mem_insert_of_mem hf),
          ⟨le_of_eq (hx₁.1 g (Finset.mem_insert_self g F)).symm, hx₁.2.1⟩, hx₁.2.2⟩
      · have hx₂ : x ∈ ⋃ bp' ∈ ℬ₂, {y : Fin n → ℝ | (∀ f ∈ bp'.1, aeval y f = (0 : ℝ)) ∧
            (∀ p ∈ bp'.2, (0 : ℝ) < aeval y p)} := Set.mem_iUnion₂.mpr ⟨bp, hbp, hxbp⟩
        rw [← hℬ₂] at hx₂
        exact ⟨hx₂.1, ⟨le_of_lt (hx₂.2.2 g (Finset.mem_insert_self g P)), hx₂.2.1⟩,
          fun p hp ↦ hx₂.2.2 p (Finset.mem_insert_of_mem hp)⟩

/-- **Pre-Regular Semi-Algebraic Decomposition (Lemma 1)**: every conjunctive semi-algebraic
presentation `𝔖 : SemialgebraicPresentation n ℚ` decomposes as the union of the real zero sets of
finitely many pre-regular semi-algebraic systems. -/
theorem SemialgebraicPresentation.exists_preRegularSAS_decomp {n : ℕ}
    (𝔖 : SemialgebraicPresentation n ℚ) :
    ∃ Ps : Finset (PreRegularSAS n ℚ), 𝔖.zeroSet ℝ = ⋃ S ∈ Ps, S.zeroSet := by
  classical
  let P₀ : Finset (MvPolynomial (Fin n) ℚ) := 𝔖.pos ∪ 𝔖.neq.image (fun h ↦ h ^ 2)
  have h𝔖_eq : 𝔖.zeroSet ℝ =
      {x : Fin n → ℝ | (∀ f ∈ 𝔖.eqs, aeval x f = (0 : ℝ)) ∧
        (∀ g ∈ 𝔖.nonneg, (0 : ℝ) ≤ aeval x g) ∧ (∀ p ∈ P₀, (0 : ℝ) < aeval x p)} := by
    ext x
    simp only [SemialgebraicPresentation.mem_zeroSet_iff, Set.mem_ofPred_eq, P₀,
      Finset.mem_union, Finset.mem_image]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨hpos, hneq⟩ p (hp | ⟨h, hh, rfl⟩)
      · exact hpos p hp
      · rw [map_pow]
        exact sq_pos_iff.mpr (hneq h hh)
    · intro hP₀
      refine ⟨fun p hp ↦ hP₀ p (Or.inl hp), fun h hh ↦ ?_⟩
      have hsq := hP₀ (h ^ 2) (Or.inr ⟨h, hh, rfl⟩)
      rw [map_pow] at hsq
      exact sq_pos_iff.mp hsq
  obtain ⟨ℬ, hℬ⟩ := exists_finset_eq_pos_of_nonneg 𝔖.eqs 𝔖.nonneg P₀
  have hcov : ∀ bp : {bp // bp ∈ ℬ},
      ∃ Ps : Finset (PreRegularSAS n ℚ),
        {x : Fin n → ℝ | (∀ f ∈ bp.1.1, aeval x f = (0 : ℝ)) ∧
          (∀ p ∈ bp.1.2, (0 : ℝ) < aeval x p)} = ⋃ S ∈ Ps, S.zeroSet := by
    rintro ⟨⟨F', P'⟩, -⟩
    have hzl : {x : Fin n → ℝ | (∀ f ∈ F', aeval x f = (0 : ℝ)) ∧
        (∀ p ∈ P', (0 : ℝ) < aeval x p)} =
        zeroLocus ℝ (Ideal.span (F' : Set (MvPolynomial (Fin n) ℚ))) ∩
          {x : Fin n → ℝ | ∀ p ∈ P', (0 : ℝ) < aeval x p} := by
      ext x
      simp [zeroLocus_span]
    rw [hzl]
    exact exists_preRegularSAS_ideal_pos P' (Ideal.span (F' : Set (MvPolynomial (Fin n) ℚ)))
  choose Ps_bp hPs_bp using hcov
  refine ⟨ℬ.attach.biUnion Ps_bp, ?_⟩
  rw [h𝔖_eq, hℬ]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and, exists_prop]
  constructor
  · rintro ⟨bp, hbp, hxbp⟩
    rw [hPs_bp ⟨bp, hbp⟩, Set.mem_iUnion₂] at hxbp
    obtain ⟨S, hS, hxS⟩ := hxbp
    exact ⟨S, ⟨⟨bp, hbp⟩, hS⟩, hxS⟩
  · rintro ⟨S, ⟨bp, hS⟩, hxS⟩
    refine ⟨bp.1, bp.2, ?_⟩
    rw [hPs_bp bp]
    exact Set.mem_iUnion₂.mpr ⟨S, hS, hxS⟩

end Lemma1

/-! ### 2. Openness of PRSAS Projections and Conversion to RSAS (Lemma 3) -/

section Lemma3

private lemma continuous_aeval_fin {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    Continuous (fun x : Fin n → ℝ ↦ aeval (R := ℚ) x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact continuous_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | mul_X a i ha => simp only [map_mul, aeval_X]; exact ha.mul (continuous_apply i)

private lemma exists_box_ball_of_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (x₀ : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ z : Fin n → ℝ, (∀ k : Fin n, |z k - x₀ k| < η) → |f z - f x₀| < ε := by
  classical
  have hmem : f ⁻¹' Set.Ioo (f x₀ - ε) (f x₀ + ε) ∈ nhds x₀ :=
    hf.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (sub_lt_self _ hε) (lt_add_of_pos_right _ hε))
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, t, htx, hts⟩ := hmem
  have hex : ∀ k : I, ∃ r > 0, ∀ y : ℝ, |y - x₀ k.1| < r → y ∈ t k.1 := fun k ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (htx k.1)
    exact ⟨r, hr_pos, fun y hy ↦ hr_sub (by simpa [Real.dist_eq] using hy)⟩
  choose r hr_pos hr_sub using hex
  let S : Finset ℝ := insert 1 (I.attach.image fun k ↦ r k)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let η : ℝ := S.inf' hS_ne id
  refine ⟨η, (Finset.lt_inf'_iff hS_ne).mpr fun a ha ↦ ?_, fun z hz ↦ ?_⟩
  · rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact zero_lt_one
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp ha'
      exact hr_pos k
  · have hz_pi : z ∈ Set.pi (I : Set (Fin n)) t := fun k hk ↦ by
      have hle : η ≤ r ⟨k, hk⟩ :=
        Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩))
      exact hr_sub ⟨k, hk⟩ (z k) ((hz k).trans_le hle)
    have hfx := hts hz_pi
    exact abs_sub_lt_iff.mpr ⟨by linarith [hfx.2], by linarith [hfx.1]⟩

private lemma exists_box_ball_finset_pos {n : ℕ} (P : Finset (MvPolynomial (Fin n) ℚ))
    (x₀ : Fin n → ℝ) (hx₀ : ∀ p ∈ P, (0 : ℝ) < aeval x₀ p) :
    ∃ η > 0, ∀ z : Fin n → ℝ, (∀ k, |z k - x₀ k| < η) →
      ∀ p ∈ P, (0 : ℝ) < aeval z p := by
  classical
  have hex : ∀ p : {p // p ∈ P}, ∃ η > 0, ∀ z : Fin n → ℝ,
      (∀ k, |z k - x₀ k| < η) → (0 : ℝ) < aeval z p.1 := by
    rintro ⟨p, hp⟩
    have hpos : 0 < aeval (R := ℚ) x₀ p := hx₀ p hp
    obtain ⟨η, hη, hball⟩ := exists_box_ball_of_continuous (continuous_aeval_fin p) x₀ hpos
    refine ⟨η, hη, fun z hz ↦ ?_⟩
    have hlt := (abs_sub_lt_iff.mp (hball z hz)).2
    linarith
  choose η hη_pos hη_ball using hex
  let S : Finset ℝ := insert 1 (P.attach.image η)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := S.inf' hS_ne id
  refine ⟨δ, (Finset.lt_inf'_iff hS_ne).mpr fun a ha ↦ ?_, fun z hz p hp ↦ ?_⟩
  · rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact zero_lt_one
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp ha'
      exact hη_pos q
  · have hle : δ ≤ η ⟨p, hp⟩ := Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨p, hp⟩, Finset.mem_attach _ _, rfl⟩))
    exact hη_ball ⟨p, hp⟩ z (fun k ↦ (hz k).trans_le hle)

private lemma exists_box_ball_finset_ne_zero {n : ℕ} (B : Finset (MvPolynomial (Fin n) ℚ))
    (x₀ : Fin n → ℝ) (hx₀ : ∀ b ∈ B, aeval x₀ b ≠ (0 : ℝ)) :
    ∃ η > 0, ∀ z : Fin n → ℝ, (∀ k, |z k - x₀ k| < η) →
      ∀ b ∈ B, aeval z b ≠ (0 : ℝ) := by
  obtain ⟨η, hη, hball⟩ := exists_box_ball_finset_pos (B.image (· ^ 2)) x₀ fun q hq ↦ by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
    rw [map_pow]
    exact sq_pos_iff.mpr (hx₀ b hb)
  refine ⟨η, hη, fun z hz b hb ↦ ?_⟩
  have hsq := hball z hz (b ^ 2) (Finset.mem_image_of_mem _ hb)
  rw [map_pow] at hsq
  exact sq_pos_iff.mp hsq

private lemma aeval_mainDeriv_ne_zero_of_mem_preRegularSAS {n : ℕ} (S : PreRegularSAS n ℚ)
    {x : Fin n → ℝ} (hx : x ∈ S.zeroSet) {t : MvPolynomial (Fin n) ℚ} (ht : t ∈ S.chain) :
    aeval x (mainDeriv t) ≠ (0 : ℝ) := by
  have hx' := (PreRegularSAS.mem_zeroSet_iff S x).mp hx
  have hprod_ne : aeval (R := ℚ) x (∏ b ∈ S.guards, b) ≠ (0 : ℝ) := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ hx'.1 b hb
  obtain ⟨q, hq⟩ := S.borderPoly_dvd_prod
  have hbp_ne : aeval (R := ℚ) x (borderPoly S.chain S.ineqs) ≠ (0 : ℝ) := by
    intro h0
    apply hprod_ne
    rw [hq, map_mul, h0, zero_mul]
  have hbp_ext : aeval (extendFree S.chain (projFree S.chain x))
      (borderPoly S.chain S.ineqs) ≠ (0 : ℝ) := by
    have heq : aeval (extendFree S.chain (projFree S.chain x))
        (borderPoly S.chain S.ineqs) = aeval (R := ℚ) x (borderPoly S.chain S.ineqs) := by
      refine eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
      obtain ⟨i, rfl⟩ := exists_freeEmb_eq_of_mem_freeVars
        (IsSquarefreeRegularSystem.vars_borderPoly_subset_freeVars S.isSquarefreeRegularSystem hv)
      rw [extendFree_def, combineVars_freeEmb, projFree_apply]
    rwa [heq]
  have hres_ext := aeval_extendFree_iteratedResultant_mainDeriv_ne_zero
    (projFree S.chain x) hbp_ext ht
  have hres_x : aeval (R := ℚ) x (iteratedResultant (mainDeriv t) S.chain) ≠ (0 : ℝ) := by
    have hsub : (iteratedResultant (mainDeriv t) S.chain).vars ⊆ freeVars S.chain := by
      intro w hw
      rw [mem_freeVars_iff, mem_algVars_iff]
      rintro ⟨s, hs, hsw⟩
      exact notMem_vars_iteratedResultant_of_mainVar_eq_some (mainDeriv t) hs hsw hw
    have heq : aeval (extendFree S.chain (projFree S.chain x))
        (iteratedResultant (mainDeriv t) S.chain) =
        aeval (R := ℚ) x (iteratedResultant (mainDeriv t) S.chain) := by
      refine eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
      obtain ⟨i, rfl⟩ := exists_freeEmb_eq_of_mem_freeVars (hsub hv)
      rw [extendFree_def, combineVars_freeEmb, projFree_apply]
    rwa [heq] at hres_ext
  intro hmd0
  have hker : Ideal.span (insert (mainDeriv t) (S.chain : Set (MvPolynomial (Fin n) ℚ))) ≤
      RingHom.ker (aeval (R := ℚ) x) := by
    refine Ideal.span_le.mpr fun q hq ↦ ?_
    rcases Set.mem_insert_iff.mp hq with rfl | hqT
    · exact hmd0
    · exact hx'.2.1 q hqT
  exact hres_x (hker (iteratedResultant_mem_ideal_span (mainDeriv t) S.chain))

private lemma exists_sign_flip_interval_of_hasDerivAt {P : Polynomial ℝ} {z₀ f' δ : ℝ}
    (h0 : P.eval z₀ = 0) (hderiv : HasDerivAt (fun z ↦ P.eval z) f' z₀)
    (hf' : f' ≠ 0) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ P.eval (z₀ - r) * P.eval (z₀ + r) < 0 := by
  have htend := hderiv.tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  have hε : 0 < |f'| / 2 := half_pos (abs_pos.mpr hf')
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := htend (|f'| / 2) hε
  let r : ℝ := min (r₀ / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀) (half_pos hδ)
  have hr_lt_r₀ : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_lt_δ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hplus := hr₀_ball hr_pos.ne' (by simpa [Real.dist_eq, abs_of_pos hr_pos] using hr_lt_r₀)
  have hminus := hr₀_ball (neg_ne_zero.mpr hr_pos.ne')
    (by simpa [Real.dist_eq, abs_neg, abs_of_pos hr_pos] using hr_lt_r₀)
  simp only [Real.dist_eq, smul_eq_mul, h0, sub_zero] at hplus hminus
  have hmul : (r⁻¹ * P.eval (z₀ + r)) * ((-r)⁻¹ * P.eval (z₀ + -r)) > 0 := by
    rcases lt_or_gt_of_ne hf' with hf_neg | hf_pos
    · have h1 : r⁻¹ * P.eval (z₀ + r) < f' / 2 := by
        have := (abs_sub_lt_iff.mp hplus).1
        rw [abs_of_neg hf_neg] at this
        linarith
      have h2 : (-r)⁻¹ * P.eval (z₀ + -r) < f' / 2 := by
        have := (abs_sub_lt_iff.mp hminus).1
        rw [abs_of_neg hf_neg] at this
        linarith
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have h1 : f' / 2 < r⁻¹ * P.eval (z₀ + r) := by
        have := (abs_sub_lt_iff.mp hplus).2
        rw [abs_of_pos hf_pos] at this
        linarith
      have h2 : f' / 2 < (-r)⁻¹ * P.eval (z₀ + -r) := by
        have := (abs_sub_lt_iff.mp hminus).2
        rw [abs_of_pos hf_pos] at this
        linarith
      exact mul_pos (by linarith) (by linarith)
  have hrew : (r⁻¹ * P.eval (z₀ + r)) * ((-r)⁻¹ * P.eval (z₀ + -r)) =
      -((r⁻¹) ^ 2 * (P.eval (z₀ - r) * P.eval (z₀ + r))) := by
    rw [sub_eq_add_neg, inv_neg]
    ring
  rw [hrew] at hmul
  have hpos_prod : (r⁻¹) ^ 2 * (-(P.eval (z₀ - r) * P.eval (z₀ + r))) > 0 := by linarith
  have hr2 : 0 < (r⁻¹) ^ 2 := sq_pos_of_pos (inv_pos.mpr hr_pos)
  exact ⟨r, hr_pos, hr_lt_δ, by linarith [(mul_pos_iff_of_pos_left hr2).mp hpos_prod]⟩

private lemma exists_root_uIcc_of_mul_neg {n : ℕ} (t₀ : MvPolynomial (Fin n) ℚ)
    (w₀ : Fin n → ℝ) (v₀ : Fin n) {a b : ℝ}
    (hmul : aeval (Function.update w₀ v₀ a) t₀ * aeval (Function.update w₀ v₀ b) t₀ < 0) :
    ∃ z₀ ∈ Set.uIcc a b, aeval (Function.update w₀ v₀ z₀) t₀ = (0 : ℝ) := by
  let f : ℝ → ℝ := fun z ↦ aeval (Function.update w₀ v₀ z) t₀
  have hf_cont : Continuous f := by
    let P : Polynomial ℝ :=
      (splitVarEquiv ℚ v₀ t₀).map (aeval (R := ℚ) (w₀ ∘ Subtype.val)).toRingHom
    have hfeq : f = fun z ↦ P.eval z := funext fun z ↦ aeval_update_eq_eval_splitVarEquiv v₀ w₀ z t₀
    rw [hfeq]
    exact P.continuous
  have hiv := intermediate_value_uIcc (a := a) (b := b) hf_cont.continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (f a) (f b) := by
    rw [Set.mem_uIcc]
    rcases mul_neg_iff.mp hmul with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
    · exact Or.inr ⟨hb_neg.le, ha_pos.le⟩
    · exact Or.inl ⟨ha_neg.le, hb_pos.le⟩
  exact hiv h0_mem

private lemma exists_backward_box_lifting {n : ℕ} (S : PreRegularSAS n ℚ)
    {x : Fin n → ℝ} (hx : x ∈ S.zeroSet) :
    ∀ m : ℕ, m ≤ (algVars S.chain).card →
      ∃ δ > 0,
        ∀ (u' : Fin (freeVars S.chain).card → ℝ) (y_pre : Fin (algVars S.chain).card → ℝ),
          (∀ i, |u' i - projFree S.chain x i| < δ) →
          (∀ j : Fin (algVars S.chain).card, j.1 < m → |y_pre j - projAlg S.chain x j| < δ) →
          ∃ y' : Fin (algVars S.chain).card → ℝ,
            (∀ j : Fin (algVars S.chain).card, j.1 < m → y' j = y_pre j) ∧
            (∀ t ∈ S.chain, ∀ j : Fin (algVars S.chain).card,
              mainVar t = some (algEmb S.chain j) → m ≤ j.1 →
              aeval (combineVars S.chain u' y') t = (0 : ℝ)) ∧
            (∀ b ∈ S.guards, aeval (combineVars S.chain u' y') b ≠ (0 : ℝ)) ∧
            (∀ p ∈ S.ineqs, (0 : ℝ) < aeval (combineVars S.chain u' y') p) := by
  let T := S.chain
  let P := S.ineqs
  let B := S.guards
  let u := projFree T x
  let y := projAlg T x
  let da := (algVars T).card
  have hx' := (PreRegularSAS.mem_zeroSet_iff S x).mp hx
  suffices hrev : ∀ k : ℕ, k ≤ da →
      ∃ δ > 0,
        ∀ (u' : Fin (freeVars T).card → ℝ) (y_pre : Fin da → ℝ),
          (∀ i, |u' i - u i| < δ) →
          (∀ j : Fin da, j.1 < da - k → |y_pre j - y j| < δ) →
          ∃ y' : Fin da → ℝ,
            (∀ j : Fin da, j.1 < da - k → y' j = y_pre j) ∧
            (∀ t ∈ T, ∀ j : Fin da,
              mainVar t = some (algEmb T j) → da - k ≤ j.1 →
              aeval (combineVars T u' y') t = (0 : ℝ)) ∧
            (∀ b ∈ B, aeval (combineVars T u' y') b ≠ (0 : ℝ)) ∧
            (∀ p ∈ P, (0 : ℝ) < aeval (combineVars T u' y') p) by
    intro m hm
    obtain ⟨δ, hδ, hclaim⟩ := hrev (da - m) (Nat.sub_le da m)
    rw [Nat.sub_sub_self hm] at hclaim
    exact ⟨δ, hδ, hclaim⟩
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨η₁, hη₁, hB⟩ := exists_box_ball_finset_ne_zero B x hx'.1
    obtain ⟨η₂, hη₂, hP⟩ := exists_box_ball_finset_pos P x hx'.2.2
    let δ := min η₁ η₂
    refine ⟨δ, lt_min hη₁ hη₂, fun u' y_pre hu' hy_pre ↦ ⟨y_pre, fun _ _ ↦ rfl, ?_, ?_, ?_⟩⟩
    · intro _ _ j _ hj
      exfalso
      have := j.2
      omega
    · refine hB (combineVars T u' y_pre) fun v ↦ ?_
      rcases splitCoordsEquiv_cases T v with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
      · rw [combineVars_freeEmb]
        simpa [u, projFree_apply] using (hu' i).trans_le (min_le_left η₁ η₂)
      · rw [combineVars_algEmb]
        simpa [y, projAlg_apply] using (hy_pre j (by simp)).trans_le (min_le_left η₁ η₂)
    · refine hP (combineVars T u' y_pre) fun v ↦ ?_
      rcases splitCoordsEquiv_cases T v with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
      · rw [combineVars_freeEmb]
        simpa [u, projFree_apply] using (hu' i).trans_le (min_le_right η₁ η₂)
      · rw [combineVars_algEmb]
        simpa [y, projAlg_apply] using (hy_pre j (by simp)).trans_le (min_le_right η₁ η₂)
  | succ k ih =>
    intro hk_le
    obtain ⟨δ₁, hδ₁, hIH⟩ := ih (Nat.le_of_succ_le hk_le)
    let m := da - (k + 1)
    have hm_lt : m < da := by omega
    have hsucc_eq : da - k = m + 1 := by omega
    rw [hsucc_eq] at hIH
    let j₀ : Fin da := ⟨m, hm_lt⟩
    let v₀ : Fin n := algEmb T j₀
    obtain ⟨t₀, ht₀T, ht₀_mv⟩ := mem_algVars_iff.mp (algEmb_mem_algVars T j₀)
    let P_x : Polynomial ℝ :=
      (splitVarEquiv ℚ v₀ t₀).map (aeval (R := ℚ) (x ∘ Subtype.val)).toRingHom
    have hPx_0 : P_x.eval (x v₀) = 0 := by
      rw [← aeval_eq_eval_splitVarEquiv v₀ x t₀]
      exact hx'.2.1 t₀ ht₀T
    have hPx_deriv : P_x.derivative.eval (x v₀) ≠ 0 := by
      have h1 : P_x.derivative =
          (splitVarEquiv ℚ v₀ (pderiv v₀ t₀)).map (aeval (R := ℚ) (x ∘ Subtype.val)).toRingHom := by
        dsimp only [P_x]
        rw [Polynomial.derivative_map, ← splitVarEquiv_pderiv]
      rw [h1, ← aeval_eq_eval_splitVarEquiv v₀ x (pderiv v₀ t₀),
        ← mainDeriv_eq_pderiv_of_mainVar_eq_some ht₀_mv]
      exact aeval_mainDeriv_ne_zero_of_mem_preRegularSAS S hx ht₀T
    obtain ⟨r, hr_pos, hr_lt, hsign⟩ := exists_sign_flip_interval_of_hasDerivAt
      hPx_0 (P_x.hasDerivAt (x v₀)) hPx_deriv hδ₁
    let x_minus := Function.update x v₀ (x v₀ - r)
    let x_plus := Function.update x v₀ (x v₀ + r)
    have hminus_eq : aeval (R := ℚ) x_minus t₀ = P_x.eval (x v₀ - r) :=
      aeval_update_eq_eval_splitVarEquiv v₀ x (x v₀ - r) t₀
    have hplus_eq : aeval (R := ℚ) x_plus t₀ = P_x.eval (x v₀ + r) :=
      aeval_update_eq_eval_splitVarEquiv v₀ x (x v₀ + r) t₀
    have hm_ne : aeval (R := ℚ) x_minus t₀ ≠ (0 : ℝ) := by
      rw [hminus_eq]
      intro h0
      rw [h0, zero_mul] at hsign
      exact lt_irrefl 0 hsign
    have hp_ne : aeval (R := ℚ) x_plus t₀ ≠ (0 : ℝ) := by
      rw [hplus_eq]
      intro h0
      rw [h0, mul_zero] at hsign
      exact lt_irrefl 0 hsign
    obtain ⟨η_m, hη_m, hball_m⟩ := exists_box_ball_of_continuous (continuous_aeval_fin t₀)
      x_minus (half_pos (abs_pos.mpr hm_ne))
    obtain ⟨η_p, hη_p, hball_p⟩ := exists_box_ball_of_continuous (continuous_aeval_fin t₀)
      x_plus (half_pos (abs_pos.mpr hp_ne))
    let δ := min δ₁ (min η_m η_p)
    have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hη_m hη_p)
    refine ⟨δ, hδ_pos, fun u' y_pre hu' hy_pre ↦ ?_⟩
    let w₀ := combineVars T u' y_pre
    have hbox_other : ∀ w ∈ t₀.vars, w ≠ v₀ → |w₀ w - x w| < min η_m η_p := by
      intro w hw_vars hw_ne
      rcases splitCoordsEquiv_cases T w with ⟨i, _, rfl⟩ | ⟨j, _, rfl⟩
      · simpa [w₀, u] using (hu' i).trans_le (min_le_right _ _)
      · have hj_le : algEmb T j ≤ v₀ := le_of_mem_vars_of_mainVar_eq_some ht₀_mv hw_vars
        have hj_lt : j < j₀ := (algEmb T).lt_iff_lt.mp (lt_of_le_of_ne hj_le hw_ne)
        simpa [w₀, y] using (hy_pre j hj_lt).trans_le (min_le_right _ _)
    have hclose_m : ∀ w ∈ t₀.vars, |Function.update w₀ v₀ (x v₀ - r) w - x_minus w| < η_m := by
      intro w hw
      by_cases hwv : w = v₀
      · subst hwv; simp [x_minus, hη_m]
      · simp only [x_minus, Function.update_of_ne hwv]
        exact (hbox_other w hw hwv).trans_le (min_le_left _ _)
    have hclose_p : ∀ w ∈ t₀.vars, |Function.update w₀ v₀ (x v₀ + r) w - x_plus w| < η_p := by
      intro w hw
      by_cases hwv : w = v₀
      · subst hwv; simp [x_plus, hη_p]
      · simp only [x_plus, Function.update_of_ne hwv]
        exact (hbox_other w hw hwv).trans_le (min_le_right _ _)
    let w_minus := Function.update (fun w ↦ if w ∈ t₀.vars then w₀ w else x_minus w) v₀ (x v₀ - r)
    let w_plus := Function.update (fun w ↦ if w ∈ t₀.vars then w₀ w else x_plus w) v₀ (x v₀ + r)
    have hm_eval_eq : aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ - r)) t₀ =
        aeval (R := ℚ) w_minus t₀ := by
      refine eval₂Hom_congr' rfl (fun w hw _ ↦ ?_) rfl
      by_cases hwv : w = v₀
      · subst hwv; simp [w_minus]
      · simp [w_minus, hwv, hw]
    have hp_eval_eq : aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ + r)) t₀ =
        aeval (R := ℚ) w_plus t₀ := by
      refine eval₂Hom_congr' rfl (fun w hw _ ↦ ?_) rfl
      by_cases hwv : w = v₀
      · subst hwv; simp [w_plus]
      · simp [w_plus, hwv, hw]
    have hm_dist : |aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ - r)) t₀ -
        aeval (R := ℚ) x_minus t₀| < |aeval (R := ℚ) x_minus t₀| / 2 := by
      rw [hm_eval_eq]
      refine hball_m w_minus fun w ↦ ?_
      by_cases hwv : w = v₀
      · subst hwv; simp [w_minus, x_minus, hη_m]
      · by_cases hwt : w ∈ t₀.vars
        · simp only [w_minus, Function.update_of_ne hwv, hwt, ↓reduceIte]
          simpa [Function.update_of_ne hwv] using hclose_m w hwt
        · simp [w_minus, Function.update_of_ne hwv, hwt, hη_m]
    have hp_dist : |aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ + r)) t₀ -
        aeval (R := ℚ) x_plus t₀| < |aeval (R := ℚ) x_plus t₀| / 2 := by
      rw [hp_eval_eq]
      refine hball_p w_plus fun w ↦ ?_
      by_cases hwv : w = v₀
      · subst hwv; simp [w_plus, x_plus, hη_p]
      · by_cases hwt : w ∈ t₀.vars
        · simp only [w_plus, Function.update_of_ne hwv, hwt, ↓reduceIte]
          simpa [Function.update_of_ne hwv] using hclose_p w hwt
        · simp [w_plus, Function.update_of_ne hwv, hwt, hη_p]
    have hmul_w : aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ - r)) t₀ *
        aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ + r)) t₀ < 0 := by
      rw [← hminus_eq, ← hplus_eq] at hsign
      have hsame_m : (0 < aeval (R := ℚ) x_minus t₀ →
            0 < aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ - r)) t₀) ∧
          (aeval (R := ℚ) x_minus t₀ < 0 →
            aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ - r)) t₀ < 0) := by
        constructor <;> intro hs
        · have := (abs_sub_lt_iff.mp hm_dist).2
          rw [abs_of_pos hs] at this
          linarith
        · have := (abs_sub_lt_iff.mp hm_dist).1
          rw [abs_of_neg hs] at this
          linarith
      have hsame_p : (0 < aeval (R := ℚ) x_plus t₀ →
            0 < aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ + r)) t₀) ∧
          (aeval (R := ℚ) x_plus t₀ < 0 →
            aeval (R := ℚ) (Function.update w₀ v₀ (x v₀ + r)) t₀ < 0) := by
        constructor <;> intro hs
        · have := (abs_sub_lt_iff.mp hp_dist).2
          rw [abs_of_pos hs] at this
          linarith
        · have := (abs_sub_lt_iff.mp hp_dist).1
          rw [abs_of_neg hs] at this
          linarith
      rcases mul_neg_iff.mp hsign with ⟨hm_p, hp_n⟩ | ⟨hm_n, hp_p⟩
      · exact mul_neg_of_pos_of_neg (hsame_m.1 hm_p) (hsame_p.2 hp_n)
      · exact mul_neg_of_neg_of_pos (hsame_m.2 hm_n) (hsame_p.1 hp_p)
    obtain ⟨z₀, hz₀_mem, hz₀_root⟩ := exists_root_uIcc_of_mul_neg t₀ w₀ v₀ hmul_w
    have hz₀_dist : |z₀ - y j₀| < δ₁ := by
      have hyj : y j₀ = x v₀ := projAlg_apply T x j₀
      rw [hyj]
      have hle : z₀ ∈ Set.Icc (x v₀ - r) (x v₀ + r) := by
        rwa [Set.uIcc_of_le (by linarith)] at hz₀_mem
      have habs : |z₀ - x v₀| ≤ r := abs_sub_le_iff.mpr ⟨by linarith [hle.2], by linarith [hle.1]⟩
      exact habs.trans_lt hr_lt
    let y_pre' := Function.update y_pre j₀ z₀
    obtain ⟨y', hy'_eq, hy'_chain, hy'_guards, hy'_ineqs⟩ := hIH u' y_pre'
      (fun i ↦ (hu' i).trans_le (min_le_left _ _))
      fun j hj ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | hj_eq
        · have hne : j ≠ j₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hj_lt
          simp only [y_pre', Function.update_of_ne hne]
          exact (hy_pre j hj_lt).trans_le (min_le_left _ _)
        · have heqj : j = j₀ := Fin.ext hj_eq
          subst heqj
          simpa [y_pre'] using hz₀_dist
    refine ⟨y', fun j hj ↦ ?_, fun t ht j htj hm_le ↦ ?_, hy'_guards, hy'_ineqs⟩
    · have hj_lt : j.1 < m + 1 := Nat.lt_succ_of_lt hj
      have hne : j ≠ j₀ := fun h ↦ by subst h; exact Nat.lt_irrefl m hj
      rw [hy'_eq j hj_lt]
      simp [y_pre', Function.update_of_ne hne]
    · rcases Nat.eq_or_lt_of_le hm_le with hm_eq | hm_gt
      · have heqj : j = j₀ := Fin.ext hm_eq.symm
        subst heqj
        have ht_eq : t = t₀ :=
          (isTriangularSet_iff.mp S.isSquarefreeRegularSystem.isSquarefreeChain.isTriangularSet).2
            ht ht₀T (htj.trans ht₀_mv.symm)
        subst ht_eq
        have heval_eq : aeval (R := ℚ) (combineVars T u' y') t =
            aeval (R := ℚ) (Function.update w₀ v₀ z₀) t := by
          refine eval₂Hom_congr' rfl (fun w hw _ ↦ ?_) rfl
          rcases splitCoordsEquiv_cases T w with ⟨i, _, rfl⟩ | ⟨j', _, rfl⟩
          · have hne : freeEmb T i ≠ v₀ :=
              (Finset.disjoint_left.mp (disjoint_freeVars_algVars T)
                (freeEmb_mem_freeVars T i)) ∘ fun h ↦ h ▸ algEmb_mem_algVars T j₀
            simp [w₀, Function.update_of_ne hne]
          · have hj'_le : algEmb T j' ≤ v₀ := le_of_mem_vars_of_mainVar_eq_some ht₀_mv hw
            have hj'_le_j₀ : j' ≤ j₀ := (algEmb T).le_iff_le.mp hj'_le
            rcases eq_or_lt_of_le hj'_le_j₀ with rfl | hj'_lt
            · simp [v₀, hy'_eq j₀ (Nat.lt_succ_self m), y_pre']
            · have hne : algEmb T j' ≠ v₀ := fun h ↦ ne_of_lt hj'_lt ((algEmb T).injective h)
              simp only [combineVars_algEmb, Function.update_of_ne hne, w₀]
              rw [hy'_eq j' (Nat.lt_succ_of_lt hj'_lt)]
              simp [y_pre', Function.update_of_ne (Fin.ne_of_lt hj'_lt)]
        rw [heval_eq]
        exact hz₀_root
      · exact hy'_chain t ht j htj (Nat.succ_le_of_lt hm_gt)

/-- For any pre-regular semi-algebraic system `S : PreRegularSAS n ℚ`, the projection
`projFree S.chain '' S.zeroSet` is open in `Fin (freeVars S.chain).card → ℝ`. -/
theorem PreRegularSAS.isOpen_projFree_zeroSet {n : ℕ} (S : PreRegularSAS n ℚ) :
    IsOpen (projFree S.chain '' S.zeroSet) := by
  rw [isOpen_iff_forall_mem_open]
  rintro u ⟨x, hx, rfl⟩
  obtain ⟨δ, hδ, hbox⟩ := exists_backward_box_lifting S hx 0 (Nat.zero_le _)
  let U : Set (Fin (freeVars S.chain).card → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Ioo (projFree S.chain x i - δ) (projFree S.chain x i + δ)
  refine ⟨U, fun u' hu' ↦ ?_, isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo, fun i _ ↦ ?_⟩
  · have hu'_abs : ∀ i, |u' i - projFree S.chain x i| < δ := fun i ↦ by
      have hi := hu' i (Set.mem_univ i)
      exact abs_sub_lt_iff.mpr ⟨by linarith [hi.2], by linarith [hi.1]⟩
    obtain ⟨y', -, hy'_chain, hy'_guards, hy'_ineqs⟩ :=
      hbox u' 0 hu'_abs (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
    refine ⟨combineVars S.chain u' y', ?_, projFree_combineVars S.chain u' y'⟩
    refine (PreRegularSAS.mem_zeroSet_iff S _).mpr ⟨hy'_guards, fun t ht ↦ ?_, hy'_ineqs⟩
    obtain ⟨v, htv⟩ := Option.isSome_iff_exists.mp
      ((isTriangularSet_iff.mp S.isSquarefreeRegularSystem.isSquarefreeChain.isTriangularSet).1
        t ht)
    obtain ⟨j, rfl⟩ := exists_algEmb_eq_of_mem_algVars (mem_algVars_iff.mpr ⟨t, ht, htv⟩)
    exact hy'_chain t ht j htv (Nat.zero_le _)
  · exact ⟨sub_lt_self _ hδ, lt_add_of_pos_right _ hδ⟩

/-- **Pre-Regular to Regular Conversion (Lemma 3, nonempty case)**: every pre-regular
semi-algebraic system `S : PreRegularSAS n ℚ` with nonempty real zero set equals `R.zeroSet` for
some regular semi-algebraic system `R : RegularSAS n` sharing `S.chain` and `S.ineqs`. -/
theorem PreRegularSAS.exists_regularSAS_eq {n : ℕ} (S : PreRegularSAS n ℚ)
    (hne : S.zeroSet.Nonempty) :
    ∃ R : RegularSAS n, R.chain = S.chain ∧ R.ineqs = S.ineqs ∧ R.zeroSet = S.zeroSet := by
  obtain ⟨φ₀, hφ₀⟩ := S.exists_firstOrder_formula_projFree
  obtain ⟨𝒬₀, h𝒬₀⟩ := RealPolyFormula.exists_realPolyFormula_rat_of_firstOrder φ₀
  have h𝒬₀_eq : 𝒬₀.zeroSet ℝ = projFree S.chain '' S.zeroSet := h𝒬₀.trans hφ₀
  let 𝒬 : RealPolyFormula n ℚ := 𝒬₀.rename (freeEmb S.chain)
  have h𝒬₀_univ : 𝒬₀.varsSupportedOn Finset.univ := by
    rw [RealPolyFormula.varsSupportedOn_iff_vars_subset]
    exact Finset.subset_univ _
  have h𝒬_vars : 𝒬.varsSupportedOn (freeVars S.chain) := by
    refine (RealPolyFormula.varsSupportedOn_rename (freeEmb S.chain) h𝒬₀_univ).mono ?_
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    exact freeEmb_mem_freeVars S.chain i
  have h𝒬_proj : projFree S.chain '' 𝒬.zeroSet ℝ = projFree S.chain '' S.zeroSet := by
    rw [← h𝒬₀_eq]
    ext u
    simp only [𝒬, RealPolyFormula.zeroSet_rename, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [projFree_def]; exact hx
    · intro hu
      have hcomp : extendFree S.chain u ∘ freeEmb S.chain = u :=
        funext fun i ↦ by rw [Function.comp_apply, extendFree_def, combineVars_freeEmb]
      exact ⟨extendFree S.chain u, by rwa [hcomp], projFree_extendFree S.chain u⟩
  have hproj_ne : (projFree S.chain '' 𝒬.zeroSet ℝ).Nonempty := by
    rw [h𝒬_proj]
    exact hne.image _
  have hproj_open : IsOpen (projFree S.chain '' 𝒬.zeroSet ℝ) := by
    rw [h𝒬_proj]
    exact S.isOpen_projFree_zeroSet
  have hspec : ∀ u ∈ projFree S.chain '' 𝒬.zeroSet ℝ, SpecializesWell S.chain S.ineqs u := by
    intro u hu
    rw [h𝒬_proj] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    have hx' := (PreRegularSAS.mem_zeroSet_iff S x).mp hx
    have hprod_ne : aeval (R := ℚ) x (∏ b ∈ S.guards, b) ≠ (0 : ℝ) := by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun b hb ↦ hx'.1 b hb
    obtain ⟨q, hq⟩ := S.borderPoly_dvd_prod
    have hbp_ne : aeval (R := ℚ) x (borderPoly S.chain S.ineqs) ≠ (0 : ℝ) := fun h0 ↦
      hprod_ne (by rw [hq, map_mul, h0, zero_mul])
    have hbp_ext : aeval (extendFree S.chain (projFree S.chain x))
        (borderPoly S.chain S.ineqs) ≠ (0 : ℝ) := by
      have heq : aeval (extendFree S.chain (projFree S.chain x))
          (borderPoly S.chain S.ineqs) = aeval (R := ℚ) x (borderPoly S.chain S.ineqs) := by
        refine eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
        obtain ⟨i, rfl⟩ := exists_freeEmb_eq_of_mem_freeVars
          (IsSquarefreeRegularSystem.vars_borderPoly_subset_freeVars S.isSquarefreeRegularSystem hv)
        rw [extendFree_def, combineVars_freeEmb, projFree_apply]
      rwa [heq]
    exact IsSquarefreeRegularSystem.specializesWell_of_borderPoly_ne_zero
      S.isSquarefreeRegularSystem hbp_ext
  have hfib : ∀ u ∈ projFree S.chain '' 𝒬.zeroSet ℝ,
      ∃ y : Fin (algVars S.chain).card → ℝ,
        (∀ t ∈ S.chain, aeval (combineVars S.chain u y) t = (0 : ℝ)) ∧
        (∀ p ∈ S.ineqs, (0 : ℝ) < aeval (combineVars S.chain u y) p) := by
    intro u hu
    rw [h𝒬_proj] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    have hx' := (PreRegularSAS.mem_zeroSet_iff S x).mp hx
    refine ⟨projAlg S.chain x, ?_, ?_⟩
    · intro t ht; rw [combineVars_projFree_projAlg]; exact hx'.2.1 t ht
    · intro p hp; rw [combineVars_projFree_projAlg]; exact hx'.2.2 p hp
  refine ⟨⟨S.chain, S.ineqs, 𝒬, S.isSquarefreeRegularSystem, h𝒬_vars, hproj_ne, hproj_open,
    hspec, hfib⟩, rfl, rfl, ?_⟩
  ext x
  simp only [RegularSAS.mem_zeroSet_iff, PreRegularSAS.mem_zeroSet_iff, 𝒬,
    RealPolyFormula.mem_zeroSet_iff, RealPolyFormula.eval_rename]
  have hQ_mem : 𝒬₀.eval (x ∘ freeEmb S.chain) ↔
      projFree S.chain x ∈ projFree S.chain '' S.zeroSet := by
    rw [← h𝒬₀_eq, RealPolyFormula.mem_zeroSet_iff, projFree_def]; rfl
  rw [hQ_mem]
  constructor
  · rintro ⟨⟨x', hx', hxx'⟩, hC, hI⟩
    have hx'' := (PreRegularSAS.mem_zeroSet_iff S x').mp hx'
    refine ⟨fun b hb ↦ ?_, hC, hI⟩
    have heq : aeval (R := ℚ) x b = aeval (R := ℚ) x' b := by
      refine eval₂Hom_congr' rfl (fun v hv _ ↦ ?_) rfl
      obtain ⟨i, rfl⟩ := exists_freeEmb_eq_of_mem_freeVars (S.guards_vars_subset b hb hv)
      simpa [projFree_apply] using congrFun hxx'.symm i
    rw [heq]
    exact hx''.1 b hb
  · rintro ⟨hG, hC, hI⟩
    exact ⟨⟨x, (PreRegularSAS.mem_zeroSet_iff S x).mpr ⟨hG, hC, hI⟩, rfl⟩, hC, hI⟩

/-- **Pre-Regular to Regular Dichotomy (Lemma 3)**: for every pre-regular semi-algebraic system
`S : PreRegularSAS n ℚ`, either `S.zeroSet = ∅` or `S.zeroSet` equals `R.zeroSet` for some
regular semi-algebraic system `R : RegularSAS n`. -/
theorem PreRegularSAS.zeroSet_eq_empty_or_exists_regularSAS {n : ℕ} (S : PreRegularSAS n ℚ) :
    S.zeroSet = ∅ ∨
      ∃ R : RegularSAS n, R.chain = S.chain ∧ R.ineqs = S.ineqs ∧ R.zeroSet = S.zeroSet := by
  by_cases hne : S.zeroSet.Nonempty
  · exact Or.inr (S.exists_regularSAS_eq hne)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

end Lemma3

/-! ### 3. Full Real Triangular Decomposition and Formula/Projection Corollaries (Theorem 2) -/

section Theorem2

/-- **Real Triangular Decomposition (Theorem 2)**: every rational conjunctive semi-algebraic
presentation `𝔖 : SemialgebraicPresentation n ℚ` decomposes as the union of the real zero sets of
finitely many regular semi-algebraic systems. -/
theorem SemialgebraicPresentation.exists_regularSAS_decomp {n : ℕ}
    (𝔖 : SemialgebraicPresentation n ℚ) :
    ∃ ℛ : Finset (RegularSAS n), 𝔖.zeroSet ℝ = ⋃ R ∈ ℛ, R.zeroSet := by
  classical
  obtain ⟨Ps, hPs⟩ := 𝔖.exists_preRegularSAS_decomp
  let Ps_ne := Ps.filter fun S ↦ S.zeroSet.Nonempty
  have hconv : ∀ S : {S // S ∈ Ps_ne}, ∃ R : RegularSAS n, R.zeroSet = S.1.zeroSet := by
    rintro ⟨S, hS⟩
    obtain ⟨R, -, -, hR⟩ := S.exists_regularSAS_eq (Finset.mem_filter.mp hS).2
    exact ⟨R, hR⟩
  choose R_of hR_of using hconv
  refine ⟨Ps_ne.attach.image R_of, ?_⟩
  rw [hPs]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_attach, true_and, exists_prop]
  constructor
  · rintro ⟨S, hS, hxS⟩
    have hSne : S ∈ Ps_ne := Finset.mem_filter.mpr ⟨hS, ⟨x, hxS⟩⟩
    exact ⟨R_of ⟨S, hSne⟩, ⟨⟨S, hSne⟩, rfl⟩, (hR_of ⟨S, hSne⟩).symm ▸ hxS⟩
  · rintro ⟨R, ⟨S, rfl⟩, hxR⟩
    exact ⟨S.1, (Finset.mem_filter.mp S.2).1, (hR_of S).symm ▸ hxR⟩

/-- A semi-algebraic presentation `𝔖 : SemialgebraicPresentation n ℚ` admits a real solution if
and only if any RSAS decomposition `ℛ` of `𝔖` is nonempty. -/
theorem SemialgebraicPresentation.nonempty_zeroSet_iff_nonempty_regularSAS {n : ℕ}
    {𝔖 : SemialgebraicPresentation n ℚ} {ℛ : Finset (RegularSAS n)}
    (hℛ : 𝔖.zeroSet ℝ = ⋃ R ∈ ℛ, R.zeroSet) :
    (𝔖.zeroSet ℝ).Nonempty ↔ ℛ.Nonempty := by
  rw [hℛ]
  constructor
  · rintro ⟨x, hx⟩
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨R, hR, -⟩ := hx
    exact ⟨R, hR⟩
  · rintro ⟨R, hR⟩
    obtain ⟨x, hx⟩ := R.nonempty_zeroSet
    exact ⟨x, Set.mem_iUnion₂.mpr ⟨R, hR, hx⟩⟩

private def mergePresentations {n : ℕ}
    (A B : SemialgebraicPresentation n ℚ) : SemialgebraicPresentation n ℚ :=
  { eqs := A.eqs ∪ B.eqs
    nonneg := A.nonneg ∪ B.nonneg
    pos := A.pos ∪ B.pos
    neq := A.neq ∪ B.neq }

private lemma zeroSet_mergePresentations {n : ℕ} (A B : SemialgebraicPresentation n ℚ) :
    (mergePresentations A B).zeroSet ℝ = A.zeroSet ℝ ∩ B.zeroSet ℝ := by
  ext x
  simp only [mergePresentations, SemialgebraicPresentation.mem_zeroSet_iff, Set.mem_inter_iff,
    Finset.mem_union]
  refine ⟨fun ⟨hE, hN, hP, hH⟩ ↦ ⟨⟨fun f hf ↦ hE f (Or.inl hf), fun g hg ↦ hN g (Or.inl hg),
    fun p hp ↦ hP p (Or.inl hp), fun h hh ↦ hH h (Or.inl hh)⟩,
    ⟨fun f hf ↦ hE f (Or.inr hf), fun g hg ↦ hN g (Or.inr hg),
    fun p hp ↦ hP p (Or.inr hp), fun h hh ↦ hH h (Or.inr hh)⟩⟩,
    fun ⟨⟨hE₁, hN₁, hP₁, hH₁⟩, ⟨hE₂, hN₂, hP₂, hH₂⟩⟩ ↦
      ⟨fun f hf ↦ hf.elim (hE₁ f) (hE₂ f), fun g hg ↦ hg.elim (hN₁ g) (hN₂ g),
       fun p hp ↦ hp.elim (hP₁ p) (hP₂ p), fun h hh ↦ hh.elim (hH₁ h) (hH₂ h)⟩⟩

private def formulaToPresentationList {n : ℕ} :
    Bool → RealPolyFormula n ℚ → List (SemialgebraicPresentation n ℚ)
  | false, .eqZero p => [{ eqs := {p}, nonneg := ∅, pos := ∅, neq := ∅ }]
  | true, .eqZero p =>
    [{ eqs := ∅, nonneg := ∅, pos := {p}, neq := ∅ },
     { eqs := ∅, nonneg := ∅, pos := {-p}, neq := ∅ }]
  | false, .pos p => [{ eqs := ∅, nonneg := ∅, pos := {p}, neq := ∅ }]
  | true, .pos p =>
    [{ eqs := {p}, nonneg := ∅, pos := ∅, neq := ∅ },
     { eqs := ∅, nonneg := ∅, pos := {-p}, neq := ∅ }]
  | b, .not φ => formulaToPresentationList (!b) φ
  | false, .and φ ψ =>
    (formulaToPresentationList false φ).flatMap fun A ↦
      (formulaToPresentationList false ψ).map fun B ↦ mergePresentations A B
  | true, .and φ ψ => formulaToPresentationList true φ ++ formulaToPresentationList true ψ
  | false, .or φ ψ => formulaToPresentationList false φ ++ formulaToPresentationList false ψ
  | true, .or φ ψ =>
    (formulaToPresentationList true φ).flatMap fun A ↦
      (formulaToPresentationList true ψ).map fun B ↦ mergePresentations A B

private lemma zeroSet_formulaToPresentationList {n : ℕ} (φ : RealPolyFormula n ℚ) :
    ∀ (b : Bool) (x : Fin n → ℝ),
      (if b then ¬ φ.eval x else φ.eval x) ↔
        ∃ 𝔖 ∈ formulaToPresentationList b φ, x ∈ 𝔖.zeroSet ℝ := by
  induction φ with
  | eqZero p =>
    intro b x
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, formulaToPresentationList,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, SemialgebraicPresentation.mem_zeroSet_iff, Finset.mem_singleton,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, forall_eq, true_and, and_true,
      RealPolyFormula.eval_eqZero, map_neg, Left.neg_pos_iff]
    · exact ne_iff_lt_or_gt.trans or_comm
  | pos p =>
    intro b x
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, formulaToPresentationList,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, SemialgebraicPresentation.mem_zeroSet_iff, Finset.mem_singleton,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, forall_eq, true_and, and_true,
      RealPolyFormula.eval_pos, not_lt, map_neg, Left.neg_pos_iff]
    · exact le_iff_lt_or_eq.trans or_comm
  | not ψ ih =>
    intro b x
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, RealPolyFormula.eval_not, not_not,
      formulaToPresentationList, Bool.not_false, Bool.not_true]
    · simpa using ih true x
    · simpa using ih false x
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro b x
    cases b
    · have h1 := ih₁ false x
      have h2 := ih₂ false x
      simp only [Bool.false_eq_true, ↓reduceIte, RealPolyFormula.eval_and,
        formulaToPresentationList, List.mem_flatMap, List.mem_map] at h1 h2 ⊢
      rw [h1, h2]
      constructor
      · rintro ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩
        exact ⟨mergePresentations A B, ⟨A, hA, B, hB, rfl⟩,
          (zeroSet_mergePresentations A B) ▸ ⟨hxA, hxB⟩⟩
      · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, hxAB⟩
        rw [zeroSet_mergePresentations] at hxAB
        exact ⟨⟨A, hA, hxAB.1⟩, ⟨B, hB, hxAB.2⟩⟩
    · have h1 := ih₁ true x
      have h2 := ih₂ true x
      simp only [↓reduceIte, RealPolyFormula.eval_and, not_and_or,
        formulaToPresentationList, List.mem_append] at h1 h2 ⊢
      rw [h1, h2]
      exact ⟨fun h ↦ h.elim (fun ⟨A, hA, hxA⟩ ↦ ⟨A, Or.inl hA, hxA⟩)
        (fun ⟨B, hB, hxB⟩ ↦ ⟨B, Or.inr hB, hxB⟩),
        fun ⟨𝔖, h𝔖, hx𝔖⟩ ↦ h𝔖.elim (fun h ↦ Or.inl ⟨𝔖, h, hx𝔖⟩) (fun h ↦ Or.inr ⟨𝔖, h, hx𝔖⟩)⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro b x
    cases b
    · have h1 := ih₁ false x
      have h2 := ih₂ false x
      simp only [Bool.false_eq_true, ↓reduceIte, RealPolyFormula.eval_or,
        formulaToPresentationList, List.mem_append] at h1 h2 ⊢
      rw [h1, h2]
      exact ⟨fun h ↦ h.elim (fun ⟨A, hA, hxA⟩ ↦ ⟨A, Or.inl hA, hxA⟩)
        (fun ⟨B, hB, hxB⟩ ↦ ⟨B, Or.inr hB, hxB⟩),
        fun ⟨𝔖, h𝔖, hx𝔖⟩ ↦ h𝔖.elim (fun h ↦ Or.inl ⟨𝔖, h, hx𝔖⟩) (fun h ↦ Or.inr ⟨𝔖, h, hx𝔖⟩)⟩
    · have h1 := ih₁ true x
      have h2 := ih₂ true x
      simp only [↓reduceIte, RealPolyFormula.eval_or, not_or,
        formulaToPresentationList, List.mem_flatMap, List.mem_map] at h1 h2 ⊢
      rw [h1, h2]
      constructor
      · rintro ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩
        exact ⟨mergePresentations A B, ⟨A, hA, B, hB, rfl⟩,
          (zeroSet_mergePresentations A B) ▸ ⟨hxA, hxB⟩⟩
      · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, hxAB⟩
        rw [zeroSet_mergePresentations] at hxAB
        exact ⟨⟨A, hA, hxAB.1⟩, ⟨B, hB, hxAB.2⟩⟩

/-- Every quantifier-free polynomial formula `φ : RealPolyFormula n ℚ` has a real zero set equal
to the union of the zero sets of finitely many regular semi-algebraic systems. -/
theorem RealPolyFormula.exists_regularSAS_decomp {n : ℕ} (φ : RealPolyFormula n ℚ) :
    ∃ ℛ : Finset (RegularSAS n), φ.zeroSet ℝ = ⋃ R ∈ ℛ, R.zeroSet := by
  classical
  let Ps := (formulaToPresentationList false φ).toFinset
  have hcov : ∀ 𝔖 : {𝔖 // 𝔖 ∈ Ps},
      ∃ ℛ : Finset (RegularSAS n), 𝔖.1.zeroSet ℝ = ⋃ R ∈ ℛ, R.zeroSet :=
    fun 𝔖 ↦ 𝔖.1.exists_regularSAS_decomp
  choose ℛ_of hℛ_of using hcov
  refine ⟨Ps.attach.biUnion ℛ_of, ?_⟩
  ext x
  have hx_pres := zeroSet_formulaToPresentationList φ false x
  simp only [Bool.false_eq_true, ↓reduceIte] at hx_pres
  simp only [RealPolyFormula.mem_zeroSet_iff, Set.mem_iUnion, Finset.mem_biUnion,
    Finset.mem_attach, true_and, exists_prop]
  rw [hx_pres]
  constructor
  · rintro ⟨𝔖, h𝔖, hx𝔖⟩
    have hmem : 𝔖 ∈ Ps := List.mem_toFinset.mpr h𝔖
    rw [hℛ_of ⟨𝔖, hmem⟩, Set.mem_iUnion₂] at hx𝔖
    obtain ⟨R, hR, hxR⟩ := hx𝔖
    exact ⟨R, ⟨⟨𝔖, hmem⟩, hR⟩, hxR⟩
  · rintro ⟨R, ⟨𝔖, hR⟩, hxR⟩
    refine ⟨𝔖.1, List.mem_toFinset.mp 𝔖.2, ?_⟩
    rw [hℛ_of 𝔖]
    exact Set.mem_iUnion₂.mpr ⟨R, hR, hxR⟩

private lemma exists_denom_intPoly_eq_C_mul_proj {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    ∃ (D : ℕ) (pℤ : MvPolynomial (Fin n) ℤ), 0 < D ∧
      pℤ.map (Int.castRingHom ℚ) = C (D : ℚ) * p := by
  classical
  let D : ℕ := p.support.prod fun d ↦ (p.coeff d).den
  have hD : 0 < D := Finset.prod_pos fun d _ ↦ Rat.pos (p.coeff d)
  let cℤ : (Fin n →₀ ℕ) → ℤ := fun d ↦
    if d ∈ p.support then
      (p.coeff d).num * ((p.support.erase d).prod fun d' ↦ (p.coeff d').den : ℕ)
    else 0
  let pℤ : MvPolynomial (Fin n) ℤ := ∑ d ∈ p.support, monomial d (cℤ d)
  refine ⟨D, pℤ, hD, ?_⟩
  ext d
  rw [coeff_map, coeff_C_mul]
  change ((pℤ.coeff d : ℤ) : ℚ) = (D : ℚ) * p.coeff d
  have hpℤ_coeff : pℤ.coeff d = if d ∈ p.support then cℤ d else 0 := by
    simp only [pℤ, coeff_sum, coeff_monomial]
    split_ifs with hd
    · rw [Finset.sum_eq_single d (fun d' _ hne ↦ ite_eq_right hne) (fun habs ↦ absurd hd habs),
        ite_eq_left rfl]
    · exact Finset.sum_eq_zero fun d' hd' ↦ ite_eq_right fun heq ↦ absurd (heq ▸ hd') hd
  rw [hpℤ_coeff]
  split_ifs with hd
  · simp only [cℤ, hd, ↓reduceIte, Int.cast_mul, Int.cast_natCast]
    have hD_fac : D = (p.coeff d).den * (p.support.erase d).prod fun d' ↦ (p.coeff d').den :=
      (Finset.mul_prod_erase p.support (fun d' ↦ (p.coeff d').den) hd).symm
    rw [hD_fac, Nat.cast_mul, ← Rat.den_mul_eq_num (p.coeff d)]
    ring
  · rw [Int.cast_zero, notMem_support_iff.mp hd, mul_zero]

private def listConjFormulaProj {α : Type*} {d : ℕ} :
    List ((Language.ring.sum Language.order).BoundedFormula α d) →
      (Language.ring.sum Language.order).BoundedFormula α d
  | [] => ⊤
  | φ :: l => φ ⊓ listConjFormulaProj l

private lemma realize_listConjFormulaProj {α : Type*} {d : ℕ}
    {M : Type*} [(Language.ring.sum Language.order).Structure M]
    (l : List ((Language.ring.sum Language.order).BoundedFormula α d))
    (v : α → M) (xs : Fin d → M) :
    (listConjFormulaProj l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listConjFormulaProj]
  | cons φ l ih => simp [listConjFormulaProj, ih]

/-- **Coordinate Projection RSAS Decomposition**: for any rational semi-algebraic presentation
`𝔖 : SemialgebraicPresentation (m + r) ℚ`, the coordinate projection forgetting the first `m`
variables equals the union of the real zero sets of finitely many `RegularSAS r` systems. -/
theorem SemialgebraicPresentation.exists_regularSAS_decomp_proj_drop {m r : ℕ}
    (𝔖 : SemialgebraicPresentation (m + r) ℚ) :
    ∃ ℛ : Finset (RegularSAS r),
      (fun x : Fin (m + r) → ℝ ↦ fun j : Fin r ↦ x (Fin.natAdd m j)) '' 𝔖.zeroSet ℝ =
        ⋃ R ∈ ℛ, R.zeroSet := by
  classical
  let _ := Ring.compatibleRingOfRing ℝ
  let _ := Language.orderStructure ℝ
  let splitVar : Fin (m + r) → Fin r ⊕ Fin m := fun i ↦
    if hi : i.1 < m then Sum.inr ⟨i.1, hi⟩ else Sum.inl ⟨i.1 - m, by omega⟩
  let combineDrop : (Fin r → ℝ) → (Fin m → ℝ) → Fin (m + r) → ℝ := fun u y i ↦
    Sum.elim u y (splitVar i)
  have hcombine_drop : ∀ (u : Fin r → ℝ) (y : Fin m → ℝ) (j : Fin r),
      combineDrop u y (Fin.natAdd m j) = u j := fun u y j ↦ by
    simp [combineDrop, splitVar]
  have hcombine_recover : ∀ (x : Fin (m + r) → ℝ),
      combineDrop (fun j ↦ x (Fin.natAdd m j)) (fun i ↦ x ⟨i.1, by omega⟩) = x := fun x ↦ by
    ext k
    by_cases hk : k.1 < m
    · simp [combineDrop, splitVar, hk]
    · have hnat : Fin.natAdd m ⟨k.1 - m, by omega⟩ = k := Fin.ext (by simp; omega)
      simp [combineDrop, splitVar, hk, hnat]
  have haev : ∀ (x : Fin (m + r) → ℝ) (q : MvPolynomial (Fin (m + r)) ℤ),
      aeval x q = aeval x (q.map (Int.castRingHom ℚ)) := fun x q ↦ by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  have hex_term : ∀ p : MvPolynomial (Fin (m + r)) ℚ,
      ∃ (t : (Language.ring.sum Language.order).Term (Fin r ⊕ Fin m)) (D : ℝ),
        0 < D ∧ ∀ (u : Fin r → ℝ) (y : Fin m → ℝ),
          t.realize (Sum.elim u y) = D * aeval (combineDrop u y) p := by
    intro p
    obtain ⟨D, pℤ, hD, hpℤ⟩ := exists_denom_intPoly_eq_C_mul_proj p
    obtain ⟨t, ht⟩ := Term.toMvPolynomial_surjective (L := Language.order) (rename splitVar pℤ)
    refine ⟨t, (D : ℝ), Nat.cast_pos.mpr hD, fun u y ↦ ?_⟩
    rw [Term.realize_eq_aeval_toMvPolynomial, ht, aeval_rename]
    have hcomp : Sum.elim u y ∘ splitVar = combineDrop u y := rfl
    rw [hcomp, haev (combineDrop u y) pℤ, hpℤ, map_mul, aeval_C]
    simp
  obtain ⟨zT, hzT_mv⟩ :=
    Term.toMvPolynomial_surjective (L := Language.order) (0 : MvPolynomial (Fin r ⊕ Fin m) ℤ)
  have hzT : ∀ (u : Fin r → ℝ) (y : Fin m → ℝ), zT.realize (Sum.elim u y) = 0 := fun u y ↦ by
    rw [Term.realize_eq_aeval_toMvPolynomial, hzT_mv, map_zero]
  have hex_eq : ∀ f ∈ 𝔖.eqs,
      ∃ ψ : (Language.ring.sum Language.order).BoundedFormula (Fin r) m,
        ∀ (u : Fin r → ℝ) (y : Fin m → ℝ), ψ.Realize u y ↔ aeval (combineDrop u y) f = 0 := by
    intro f _; obtain ⟨t, D, hD, ht⟩ := hex_term f
    refine ⟨Term.bdEqual t zT, fun u y ↦ ?_⟩
    simp [ht u y, hzT u y, hD.ne']
  have hex_nonneg : ∀ g ∈ 𝔖.nonneg,
      ∃ ψ : (Language.ring.sum Language.order).BoundedFormula (Fin r) m,
        ∀ (u : Fin r → ℝ) (y : Fin m → ℝ), ψ.Realize u y ↔ 0 ≤ aeval (combineDrop u y) g := by
    intro g _; obtain ⟨t, D, hD, ht⟩ := hex_term g
    refine ⟨Term.le zT t, fun u y ↦ ?_⟩
    rw [Term.le, BoundedFormula.realize_rel₂, ht u y, hzT u y, relMap_leSymb]
    simp [mul_nonneg_iff_of_pos_left hD]
  have hex_pos : ∀ p ∈ 𝔖.pos,
      ∃ ψ : (Language.ring.sum Language.order).BoundedFormula (Fin r) m,
        ∀ (u : Fin r → ℝ) (y : Fin m → ℝ), ψ.Realize u y ↔ 0 < aeval (combineDrop u y) p := by
    intro p _; obtain ⟨t, D, hD, ht⟩ := hex_term p
    refine ⟨∼(Term.le t zT), fun u y ↦ ?_⟩
    rw [BoundedFormula.realize_not, Term.le, BoundedFormula.realize_rel₂, ht u y, hzT u y,
      relMap_leSymb]
    simp [mul_pos_iff_of_pos_left hD]
  have hex_neq : ∀ h ∈ 𝔖.neq,
      ∃ ψ : (Language.ring.sum Language.order).BoundedFormula (Fin r) m,
        ∀ (u : Fin r → ℝ) (y : Fin m → ℝ), ψ.Realize u y ↔ aeval (combineDrop u y) h ≠ 0 := by
    intro h _; obtain ⟨t, D, hD, ht⟩ := hex_term h
    refine ⟨∼(Term.bdEqual t zT), fun u y ↦ ?_⟩
    simp [ht u y, hzT u y, hD.ne']
  choose fe hfe using hex_eq
  choose fn hfn using hex_nonneg
  choose fp hfp using hex_pos
  choose fh hfh using hex_neq
  let lE := 𝔖.eqs.attach.toList.map fun f ↦ fe f.1 f.2
  let lN := 𝔖.nonneg.attach.toList.map fun g ↦ fn g.1 g.2
  let lP := 𝔖.pos.attach.toList.map fun p ↦ fp p.1 p.2
  let lH := 𝔖.neq.attach.toList.map fun h ↦ fh h.1 h.2
  let Φ : (Language.ring.sum Language.order).Formula (Fin r) :=
    (listConjFormulaProj lE ⊓ listConjFormulaProj lN ⊓
      (listConjFormulaProj lP ⊓ listConjFormulaProj lH)).exs
  obtain ⟨φ, hφ⟩ := RealPolyFormula.exists_realPolyFormula_rat_of_firstOrder Φ
  have hΦ_eq : {u : Fin r → ℝ | Φ.Realize u} =
      (fun x : Fin (m + r) → ℝ ↦ fun j : Fin r ↦ x (Fin.natAdd m j)) '' 𝔖.zeroSet ℝ := by
    ext u
    simp only [Φ, Set.mem_ofPred_eq, BoundedFormula.realize_exs, BoundedFormula.realize_inf,
      realize_listConjFormulaProj, Set.mem_image, SemialgebraicPresentation.mem_zeroSet_iff]
    constructor
    · rintro ⟨y, ⟨hE, hN⟩, ⟨hP, hH⟩⟩
      refine ⟨combineDrop u y, ⟨?_, ?_, ?_, ?_⟩, funext (hcombine_drop u y)⟩
      · intro f hf; exact (hfe f hf u y).mp (hE _ (List.mem_map.mpr ⟨⟨f, hf⟩, by simp, rfl⟩))
      · intro g hg; exact (hfn g hg u y).mp (hN _ (List.mem_map.mpr ⟨⟨g, hg⟩, by simp, rfl⟩))
      · intro p hp; exact (hfp p hp u y).mp (hP _ (List.mem_map.mpr ⟨⟨p, hp⟩, by simp, rfl⟩))
      · intro h hh; exact (hfh h hh u y).mp (hH _ (List.mem_map.mpr ⟨⟨h, hh⟩, by simp, rfl⟩))
    · rintro ⟨x, ⟨hE, hN, hP, hH⟩, rfl⟩
      refine ⟨fun i ↦ x ⟨i.1, by omega⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · rintro _ hm; obtain ⟨⟨f, hf⟩, _, rfl⟩ := List.mem_map.mp hm
        rw [hfe f hf, hcombine_recover]; exact hE f hf
      · rintro _ hm; obtain ⟨⟨g, hg⟩, _, rfl⟩ := List.mem_map.mp hm
        rw [hfn g hg, hcombine_recover]; exact hN g hg
      · rintro _ hm; obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hm
        rw [hfp p hp, hcombine_recover]; exact hP p hp
      · rintro _ hm; obtain ⟨⟨h, hh⟩, _, rfl⟩ := List.mem_map.mp hm
        rw [hfh h hh, hcombine_recover]; exact hH h hh
  obtain ⟨ℛ, hℛ⟩ := φ.exists_regularSAS_decomp
  exact ⟨ℛ, by rw [← hΦ_eq, ← hφ, hℛ]⟩

end Theorem2

/-! ### 4. Concrete Semi-Algebraic Decomposition Witnesses -/

section Witnesses

/-- Concrete nonempty RSAS decomposition witness on `Fin 2 → ℝ`: the open hyperbola
`x₀ * x₁ - 1 = 0 ∧ x₀ > 0` decomposes into the singleton finset `{regularSASHyperbolaWitness}`. -/
private theorem regularSASDecomp_hyperbola_witness :
    let 𝔖 : SemialgebraicPresentation 2 ℚ :=
      { eqs := {X 0 * X 1 - 1}, nonneg := ∅, pos := {X 0}, neq := ∅ }
    𝔖.zeroSet ℝ = ⋃ R ∈ ({regularSASHyperbolaWitness} : Finset (RegularSAS 2)), R.zeroSet := by
  intro 𝔖
  ext x
  simp only [SemialgebraicPresentation.mem_zeroSet_iff, 𝔖, Finset.mem_singleton,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, forall_eq, Set.mem_iUnion,
    exists_prop, exists_eq_left, regularSASHyperbolaWitness_zeroSet, Set.mem_ofPred_eq]
  tauto

/-- Concrete empty RSAS decomposition witness on `Fin 2 → ℝ`: `x₀^2 + x₁^2 + 1 = 0` decomposes
into `∅ : Finset (RegularSAS 2)`. -/
private theorem regularSASDecomp_empty_sumSq_witness :
    let 𝔖 : SemialgebraicPresentation 2 ℚ :=
      { eqs := {X 0 ^ 2 + X 1 ^ 2 + 1}, nonneg := ∅, pos := ∅, neq := ∅ }
    𝔖.zeroSet ℝ = ⋃ R ∈ (∅ : Finset (RegularSAS 2)), R.zeroSet := by
  intro 𝔖
  ext x
  simp only [SemialgebraicPresentation.mem_zeroSet_iff, 𝔖, Finset.mem_singleton,
    Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, forall_eq, map_add,
    map_pow, aeval_X, map_one, Set.mem_iUnion]
  refine iff_of_false (fun h ↦ by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    (fun ⟨_, h, _⟩ ↦ h)

end Witnesses

end PaperLib.MvPolynomial

end
