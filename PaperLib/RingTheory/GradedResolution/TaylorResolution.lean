module

public import PaperLib.Combinatorics.SetFamily.CoverFree
public import PaperLib.RingTheory.GradedResolution.TotalBetti
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# The Taylor Resolution and Cover-Free Monomial Ideals

This module constructs the Taylor complex and Taylor projective resolution of any finitely
generated monomial ideal `I = Ideal.span (Set.range fun i : ι ↦ monomial (m i) 1)` over
`MvPolynomial V R`, proves exactness via the multidegree-`β` cone homotopy, develops
cover-free monomial ideals `MvPolynomial.IsCoverFreeMonomialIdeal` together with their bridge to
`Finset.IsCoverFree`, proves the total Betti characterization of cover-free monomial ideals
(universal binomial upper bound, all-degrees equivalence, and single-degree equivalence), and
gives a concrete non-vacuity and sharpness witness on `MvPolynomial (Fin 6) ℚ`.

## Main declarations

* `MvPolynomial.taylorTerm`, `MvPolynomial.taylorSign`, `MvPolynomial.taylorDifferential`,
  `MvPolynomial.taylorAugmentation`, `MvPolynomial.taylorDifferential_comp_taylorDifferential`,
  `MvPolynomial.taylorDifferential_zero_comp_taylorAugmentation`,
  `MvPolynomial.taylorAugmentation_surjective`, `MvPolynomial.exact_taylorDifferential_zero`,
  `MvPolynomial.exact_taylorDifferential_succ`, `MvPolynomial.taylorProjectiveResolution`: the
  Taylor complex and explicit projective resolution of any finitely generated monomial ideal in
  `ModuleCat (MvPolynomial V R)`.
* `MvPolynomial.IsCoverFreeMonomialIdeal`, `MvPolynomial.isCoverFreeMonomialIdeal_def`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff`, `MvPolynomial.IsCoverFreeMonomialIdeal.mono_left`,
  `MvPolynomial.IsCoverFreeMonomialIdeal.ne_zero_of_mem`,
  `MvPolynomial.isCoverFreeMonomialIdeal_bot`, `MvPolynomial.not_isCoverFreeMonomialIdeal_top`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_exact`: cover-free monomial ideals and their core API.
* `MvPolynomial.minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain`,
  `MvPolynomial.card_minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain`,
  `MvPolynomial.isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff`,
  `MvPolynomial.isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq`,
  `MvPolynomial.IsSquarefreeMonomialIdeal.isCoverFreeMonomialIdeal_iff`: bridge between
  `MvPolynomial.IsCoverFreeMonomialIdeal` and `Finset.IsCoverFree`.
* `MvPolynomial.mvPolyTotalBetti_quotient_le_choose`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_forall_polyTotalBetti_eq`,
  `MvPolynomial.isCoverFreeMonomialIdeal_iff_polyTotalBetti_eq_of_le`: total Betti
  characterizations of `r`-cover-free monomial ideals.
* `MvPolynomial.witness_coverFreeMonomialIdeal_finSix_rat`: concrete non-vacuity and sharpness
  witness on `MvPolynomial (Fin 6) ℚ`.
-/

@[expose] public section

open scoped BigOperators DirectSum

namespace MvPolynomial

open CategoryTheory

universe uV uR

/-! ### 1. Taylor Complex and Projective Resolution -/

section TaylorComplex

section Definitions

variable (V : Type uV) (R : Type uR) [CommRing R]

/-- The `s`-th term of the Taylor complex on an index set `ι`, equal to the free
`MvPolynomial V R`-module on `{A : Finset ι // A.card = s}`. -/
noncomputable abbrev taylorTerm (ι : Type 0) (s : ℕ) :
    ModuleCat.{max uV uR} (MvPolynomial V R) :=
  TauCeti.mvPolyFreeModule V R {A : Finset ι // A.card = s}

/-- Definitional formula for `MvPolynomial.taylorTerm`. -/
theorem taylorTerm_def (ι : Type 0) (s : ℕ) :
    taylorTerm V R ι s = TauCeti.mvPolyFreeModule V R {A : Finset ι // A.card = s} := rfl

end Definitions

section Sign

/-- The Taylor sign exponent `|{x ∈ A | x < a}|` counting elements of `A` strictly preceding
`a`. -/
def taylorSign {ι : Type 0} [LinearOrder ι] (A : Finset ι) (a : ι) : ℕ :=
  (A.filter (· < a)).card

/-- Definitional formula for `MvPolynomial.taylorSign`. -/
theorem taylorSign_def {ι : Type 0} [LinearOrder ι] (A : Finset ι) (a : ι) :
    taylorSign A a = (A.filter (· < a)).card := rfl

private theorem taylorSign_singleton {ι : Type 0} [LinearOrder ι] (a : ι) :
    taylorSign ({a} : Finset ι) a = 0 := by
  rw [taylorSign_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hx; rw [Finset.mem_singleton.mp hx]; exact lt_irrefl a

private theorem taylorSign_erase_of_lt {ι : Type 0} [LinearOrder ι]
    (A : Finset ι) {a b : ι} (ha : a ∈ A) (hab : a < b) :
    taylorSign (A.erase a) b + 1 = taylorSign A b := by
  rw [taylorSign_def, taylorSign_def, Finset.filter_erase]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hab⟩)

private theorem taylorSign_erase_of_not_lt {ι : Type 0} [LinearOrder ι]
    (A : Finset ι) {a b : ι} (hba : ¬ a < b) :
    taylorSign (A.erase a) b = taylorSign A b := by
  rw [taylorSign_def, taylorSign_def, Finset.filter_erase, Finset.erase_eq_of_notMem]
  exact fun hmem ↦ hba (Finset.mem_filter.mp hmem).2

private theorem taylorSign_insert_of_lt {ι : Type 0} [LinearOrder ι]
    (A : Finset ι) {i₀ b : ι} (hi₀ : i₀ ∉ A) (hlt : i₀ < b) :
    taylorSign (insert i₀ A) b = taylorSign A b + 1 := by
  rw [taylorSign_def, taylorSign_def, Finset.filter_insert, ite_eq_left hlt]
  exact Finset.card_insert_of_notMem fun h ↦ hi₀ (Finset.mem_filter.mp h).1

private theorem taylorSign_eq_zero_of_min {ι : Type 0} [LinearOrder ι]
    (A : Finset ι) {i₀ : ι} (hmin : ∀ x ∈ A, i₀ ≤ x) :
    taylorSign A i₀ = 0 := by
  rw [taylorSign_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun x hx ↦ not_lt_of_ge (hmin x hx)

end Sign

section Differentials

variable (V : Type uV) (R : Type uR) [CommRing R] {ι : Type 0}

private lemma card_erase_eq {s : ℕ} {A : Finset ι} (hA : A.card = s + 1)
    {a : ι} (ha : a ∈ A) [DecidableEq ι] : (A.erase a).card = s := by
  rw [Finset.card_erase_of_mem ha, hA, Nat.add_sub_cancel]

private lemma card_insert_eq {s : ℕ} {A : Finset ι} (hA : A.card = s)
    {a : ι} (ha : a ∉ A) [DecidableEq ι] : (insert a A).card = s + 1 := by
  rw [Finset.card_insert_of_notMem ha, hA]

private lemma finsupp_tsub_add_tsub_cancel {α β γ : V →₀ ℕ} (h1 : γ ≤ β) (h2 : β ≤ α) :
    (α - β) + (β - γ) = α - γ := by
  ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  have hv1 := h1 v; have hv2 := h2 v; omega

private lemma finsupp_add_tsub_cancel_of_le {α β : V →₀ ℕ} (h : β ≤ α) :
    β + (α - β) = α := by
  ext v; simp only [Finsupp.add_apply, Finsupp.tsub_apply]; have hv := h v; omega

/-- The `s`-th Taylor differential `taylorTerm V R ι (s + 1) ⟶ taylorTerm V R ι s` associated to
exponent tuple `m : ι → (V →₀ ℕ)`. -/
noncomputable def taylorDifferential [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    taylorTerm V R ι (s + 1) ⟶ taylorTerm V R ι s :=
  ModuleCat.ofHom
    (DirectSum.toModule (MvPolynomial V R) {A : Finset ι // A.card = s + 1} (taylorTerm V R ι s)
      fun A ↦ LinearMap.toSpanSingleton (MvPolynomial V R) (taylorTerm V R ι s)
        (∑ a ∈ A.1.attach,
          monomial (A.1.sup m - (A.1.erase a.1).sup m) ((-1 : R) ^ taylorSign A.1 a.1) •
            TauCeti.mvPolyFreeGenerator V R ⟨A.1.erase a.1,
              by rw [Finset.card_erase_of_mem a.2, A.2, Nat.add_sub_cancel]⟩))

/-- Evaluating `taylorDifferential V R m s` on a generator `TauCeti.mvPolyFreeGenerator V R A`. -/
theorem taylorDifferential_apply_generator [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ)
    (A : {A : Finset ι // A.card = s + 1}) :
    (taylorDifferential V R m s).hom (TauCeti.mvPolyFreeGenerator V R A) =
      ∑ a ∈ A.1.attach,
        MvPolynomial.monomial (A.1.sup m - (A.1.erase a.1).sup m)
            ((-1 : R) ^ taylorSign A.1 a.1) •
          TauCeti.mvPolyFreeGenerator V R
            ⟨A.1.erase a.1, by rw [Finset.card_erase_of_mem a.2, A.2, Nat.add_sub_cancel]⟩ := by
  rw [taylorDifferential, ModuleCat.hom_ofHom, TauCeti.mvPolyFreeGenerator_eq_lof,
    DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply, one_smul]

/-- The Taylor augmentation `taylorTerm V R ι 0 ⟶ R ⧸ (monomial (m i) 1)` sending the unique
degree-`0` generator `⟨∅, rfl⟩` to `1 + I`. -/
noncomputable def taylorAugmentation (m : ι → (V →₀ ℕ)) :
    taylorTerm V R ι 0 ⟶
      TauCeti.mvPolyQuotientModule (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R))) :=
  ModuleCat.ofHom
    ((Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R))).mkQ.comp
      (DirectSum.component (MvPolynomial V R) {A : Finset ι // A.card = 0}
        (fun _ ↦ MvPolynomial V R) ⟨∅, Finset.card_empty⟩))

/-- Evaluation of `taylorAugmentation V R m` on any element of `taylorTerm V R ι 0`. -/
theorem taylorAugmentation_apply (m : ι → (V →₀ ℕ)) (x : taylorTerm V R ι 0) :
    (taylorAugmentation V R m).hom x =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R)))
        (x ⟨∅, Finset.card_empty⟩) := rfl

/-- Evaluating `taylorAugmentation V R m` on the unique basis generator `⟨∅, rfl⟩` gives `1 + I`.
-/
@[simp]
theorem taylorAugmentation_apply_generator (m : ι → (V →₀ ℕ))
    (A : {A : Finset ι // A.card = 0}) :
    (taylorAugmentation V R m).hom (TauCeti.mvPolyFreeGenerator V R A) =
      Ideal.Quotient.mk (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R))) 1 := by
  classical
  have hA : A = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp A.2)
  subst hA
  rw [taylorAugmentation_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_apply]

private lemma finset_sum_apply_component {α : Type*} {κ : Type 0} (t : Finset α)
    (f : α → DirectSum κ fun _ ↦ MvPolynomial V R) (k : κ) :
    (∑ a ∈ t, f a) k = ∑ a ∈ t, (f a) k :=
  map_sum (DirectSum.component (MvPolynomial V R) κ (fun _ ↦ MvPolynomial V R) k) f t

private lemma directSum_eq_sum_univ {κ : Type 0} [Fintype κ]
    (x : DirectSum κ fun _ ↦ MvPolynomial V R) :
    x = ∑ k : κ, x k • TauCeti.mvPolyFreeGenerator V R k := by
  classical
  refine DFinsupp.ext fun k ↦ ?_
  rw [finset_sum_apply_component, Finset.sum_eq_single k]
  · rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_same, smul_eq_mul, mul_one]
  · intro k' _ hne
    rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ k))

private lemma taylorDifferential_apply_generator_component_of_erase [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) {s : ℕ} (A : {A : Finset ι // A.card = s + 1})
    (B : {B : Finset ι // B.card = s}) {a : ι} (ha : a ∈ A.1) (hB : A.1.erase a = B.1) :
    ((taylorDifferential V R m s).hom (TauCeti.mvPolyFreeGenerator V R A)) B =
      MvPolynomial.monomial (A.1.sup m - B.1.sup m) ((-1 : R) ^ taylorSign A.1 a) := by
  rw [taylorDifferential_apply_generator, finset_sum_apply_component, Finset.sum_eq_single ⟨a, ha⟩]
  · have hsub : (⟨A.1.erase a, card_erase_eq A.2 ha⟩ : {B : Finset ι // B.card = s}) = B :=
      Subtype.ext hB
    rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of, hsub,
      DirectSum.of_eq_same, smul_eq_mul, mul_one, hB]
  · intro x _ hxne
    have hne : (⟨A.1.erase x.1, card_erase_eq A.2 x.2⟩ : {B : Finset ι // B.card = s}) ≠ B := by
      intro heq
      have heq1 : A.1.erase x.1 = B.1 := congrArg Subtype.val heq
      have hmem : a ∈ A.1.erase x.1 := Finset.mem_erase.mpr ⟨fun h ↦ hxne (Subtype.ext h.symm), ha⟩
      rw [heq1, ← hB] at hmem; exact Finset.notMem_erase a A.1 hmem
    rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
      DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_attach _ ⟨a, ha⟩))

private lemma taylorDifferential_apply_generator_component_of_not_erase [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) {s : ℕ} (A : {A : Finset ι // A.card = s + 1})
    (B : {B : Finset ι // B.card = s}) (hno : ∀ a ∈ A.1, A.1.erase a ≠ B.1) :
    ((taylorDifferential V R m s).hom (TauCeti.mvPolyFreeGenerator V R A)) B = 0 := by
  rw [taylorDifferential_apply_generator, finset_sum_apply_component]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hne : (⟨A.1.erase x.1, card_erase_eq A.2 x.2⟩ : {B : Finset ι // B.card = s}) ≠ B :=
    fun heq ↦ hno x.1 x.2 (congrArg Subtype.val heq)
  rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
    DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]

/-- Adjacent differentials in the Taylor complex compose to zero: `d (s + 1) ≫ d s = 0`. -/
theorem taylorDifferential_comp_taylorDifferential [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    taylorDifferential V R m (s + 1) ≫ taylorDifferential V R m s = 0 := by
  apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext (MvPolynomial V R)
  intro A; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.zero_comp,
    LinearMap.zero_apply]
  rw [← TauCeti.mvPolyFreeGenerator_eq_lof, taylorDifferential_apply_generator, map_sum]
  let f : ι → ι → taylorTerm V R ι s := fun a b ↦
    if h : a ∈ A.1 ∧ b ∈ A.1.erase a then
      MvPolynomial.monomial (A.1.sup m - ((A.1.erase a).erase b).sup m)
          ((-1 : R) ^ taylorSign A.1 a * (-1 : R) ^ taylorSign (A.1.erase a) b) •
        TauCeti.mvPolyFreeGenerator V R
          ⟨(A.1.erase a).erase b, card_erase_eq (card_erase_eq A.2 h.1) h.2⟩
    else 0
  have hrew : (∑ a ∈ A.1.attach, (taylorDifferential V R m s).hom
      (MvPolynomial.monomial (A.1.sup m - (A.1.erase a.1).sup m) ((-1 : R) ^ taylorSign A.1 a.1) •
        TauCeti.mvPolyFreeGenerator V R ⟨A.1.erase a.1, card_erase_eq A.2 a.2⟩)) =
      ∑ p ∈ A.1.offDiag, f p.1 p.2 := by
    have h1 : ∀ a : {x // x ∈ A.1}, (taylorDifferential V R m s).hom
        (MvPolynomial.monomial (A.1.sup m - (A.1.erase a.1).sup m)
            ((-1 : R) ^ taylorSign A.1 a.1) •
          TauCeti.mvPolyFreeGenerator V R ⟨A.1.erase a.1, card_erase_eq A.2 a.2⟩) =
        ∑ b ∈ A.1.erase a.1, f a.1 b := fun a ↦ by
      rw [LinearMap.map_smul, taylorDifferential_apply_generator, Finset.smul_sum,
        ← Finset.sum_attach (A.1.erase a.1) (f a.1)]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [f, dite_eq_left (And.intro a.2 b.2), smul_smul, monomial_mul_monomial]
      rw [finsupp_tsub_add_tsub_cancel V (Finset.sup_mono (Finset.erase_subset _ _))
        (Finset.sup_mono (Finset.erase_subset _ _))]
    have h2 : (∑ a ∈ A.1.attach, (taylorDifferential V R m s).hom
        (MvPolynomial.monomial (A.1.sup m - (A.1.erase a.1).sup m)
            ((-1 : R) ^ taylorSign A.1 a.1) •
          TauCeti.mvPolyFreeGenerator V R ⟨A.1.erase a.1, card_erase_eq A.2 a.2⟩)) =
        ∑ a ∈ A.1.attach, ∑ b ∈ A.1.erase a.1, f a.1 b :=
      Finset.sum_congr rfl fun a _ ↦ h1 a
    have hoff : (∑ a ∈ A.1, ∑ b ∈ A.1.erase a, f a b) = ∑ p ∈ A.1.offDiag, f p.1 p.2 := by
      have hdiag : A.1.offDiag = (A.1 ×ˢ A.1).filter (fun p ↦ p.1 ≠ p.2) := by
        ext p; simp [Finset.mem_offDiag, and_assoc]
      rw [hdiag, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have her_f : A.1.erase a = A.1.filter (fun b ↦ a ≠ b) := by
        ext b; simp [Finset.mem_erase, ne_comm, and_comm]
      rw [her_f, Finset.sum_filter]
    rw [h2, Finset.sum_attach A.1 (fun a ↦ ∑ b ∈ A.1.erase a, f a b), hoff]
  rw [hrew]
  refine Finset.sum_involution (fun p _ ↦ p.swap) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [Finset.mem_offDiag] at hp; dsimp only at hp; obtain ⟨ha, hb, hab⟩ := hp
    have hb_er : b ∈ A.1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have ha_er : a ∈ A.1.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    simp only [f, Prod.swap, dite_eq_left (And.intro ha hb_er), dite_eq_left (And.intro hb ha_er)]
    have her : (A.1.erase a).erase b = (A.1.erase b).erase a := by
      ext x; simp only [Finset.mem_erase]; tauto
    have hgen : (⟨(A.1.erase b).erase a, card_erase_eq (card_erase_eq A.2 hb) ha_er⟩ :
        {B : Finset ι // B.card = s}) =
        ⟨(A.1.erase a).erase b, card_erase_eq (card_erase_eq A.2 ha) hb_er⟩ :=
      Subtype.ext her.symm
    have hexp : A.1.sup m - ((A.1.erase b).erase a).sup m =
        A.1.sup m - ((A.1.erase a).erase b).sup m := by rw [her]
    rw [hgen, hexp, ← add_smul, ← map_add (MvPolynomial.monomial _)]
    have hcoeff : (-1 : R) ^ taylorSign A.1 a * (-1 : R) ^ taylorSign (A.1.erase a) b +
        (-1 : R) ^ taylorSign A.1 b * (-1 : R) ^ taylorSign (A.1.erase b) a = 0 := by
      rw [← pow_add, ← pow_add]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have h1 := taylorSign_erase_of_lt A.1 ha hlt
        have h2 := taylorSign_erase_of_not_lt A.1 (not_lt_of_gt hlt)
        rw [show taylorSign A.1 b + taylorSign (A.1.erase b) a =
            (taylorSign A.1 a + taylorSign (A.1.erase a) b) + 1 by omega,
          pow_succ, mul_neg_one, add_neg_cancel]
      · have h1 := taylorSign_erase_of_not_lt A.1 (not_lt_of_gt hgt)
        have h2 := taylorSign_erase_of_lt A.1 hb hgt
        rw [show taylorSign A.1 a + taylorSign (A.1.erase a) b =
            (taylorSign A.1 b + taylorSign (A.1.erase b) a) + 1 by omega,
          pow_succ, mul_neg_one, neg_add_cancel]
    rw [hcoeff, MvPolynomial.monomial_zero, zero_smul]
  · rintro ⟨a, b⟩ hp _ hswap; exact (Finset.mem_offDiag.mp hp).2.2 (congrArg Prod.fst hswap).symm
  · rintro ⟨a, b⟩ hp; obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    exact Finset.mem_offDiag.mpr ⟨hb, ha, hab.symm⟩
  · rintro ⟨a, b⟩ _; rfl

/-- Composition of `taylorDifferential V R m 0` with `taylorAugmentation V R m` is zero. -/
theorem taylorDifferential_zero_comp_taylorAugmentation [LinearOrder ι] (m : ι → (V →₀ ℕ)) :
    taylorDifferential V R m 0 ≫ taylorAugmentation V R m = 0 := by
  apply ModuleCat.hom_ext; apply DirectSum.linearMap_ext (MvPolynomial V R)
  intro A; apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.zero_comp,
    LinearMap.zero_apply]
  rw [← TauCeti.mvPolyFreeGenerator_eq_lof, taylorDifferential_apply_generator, map_sum]
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp A.2
  refine Finset.sum_eq_zero fun ⟨x, hx⟩ _ ↦ ?_
  have hx_eq : x = i := by rw [hi] at hx; exact Finset.mem_singleton.mp hx
  subst hx_eq
  have her : A.1.erase x = ∅ := by rw [hi, Finset.erase_singleton]
  have hsupA : A.1.sup m = m x := by rw [hi, Finset.sup_singleton]
  have hsupE : (A.1.erase x).sup m = 0 := by rw [her, Finset.sup_empty]; rfl
  have hsign : taylorSign A.1 x = 0 := by rw [hi]; exact taylorSign_singleton x
  rw [LinearMap.map_smul, taylorAugmentation_apply_generator, hsupA, hsupE, tsub_zero, hsign,
    pow_zero]
  change Ideal.Quotient.mk _ (monomial (m x) (1 : R) * 1) = 0
  rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨x, rfl⟩

/-- `taylorAugmentation V R m` is surjective. -/
theorem taylorAugmentation_surjective (m : ι → (V →₀ ℕ)) :
    Function.Surjective (taylorAugmentation V R m) := by
  classical
  intro y
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (y : MvPolynomial V R ⧸ _)
  refine ⟨DirectSum.lof (MvPolynomial V R) {A : Finset ι // A.card = 0}
    (fun _ ↦ MvPolynomial V R) ⟨∅, Finset.card_empty⟩ p, ?_⟩
  change (taylorAugmentation V R m).hom _ = _
  rw [taylorAugmentation_apply, DirectSum.lof_apply, ← hp]

/-- Exactness of the Taylor complex at homological degree `0`. -/
theorem exact_taylorDifferential_zero [LinearOrder ι] (m : ι → (V →₀ ℕ)) :
    Function.Exact (taylorDifferential V R m 0).hom (taylorAugmentation V R m).hom := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [LinearMap.mem_ker, taylorAugmentation_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
    let p : MvPolynomial V R := x ⟨∅, Finset.card_empty⟩
    have hx_eq : x = p • TauCeti.mvPolyFreeGenerator V R ⟨∅, Finset.card_empty⟩ := by
      refine DFinsupp.ext fun B ↦ ?_
      have hB : B = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp B.2)
      subst hB
      rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_apply,
        smul_eq_mul, mul_one]
    have hspan : Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R)) =
        Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) '' Set.range m) := by
      congr 1; ext q; simp [Set.mem_image]
    rw [hspan, mem_ideal_span_monomial_image] at hx
    have hex : ∀ α ∈ p.support, ∃ i : ι, m i ≤ α := fun α hα ↦ by
      obtain ⟨_, ⟨i, rfl⟩, hle⟩ := hx α hα; exact ⟨i, hle⟩
    choose idx hidx using fun (α : p.support) ↦ hex α.1 α.2
    let y : taylorTerm V R ι 1 :=
      ∑ α ∈ p.support.attach,
        monomial (α.1 - m (idx α)) (p.coeff α.1) •
          TauCeti.mvPolyFreeGenerator V R ⟨{idx α}, Finset.card_singleton _⟩
    refine ⟨y, ?_⟩
    rw [map_sum]
    conv_rhs => rw [hx_eq, p.as_sum, Finset.sum_smul, ← Finset.sum_attach p.support]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [LinearMap.map_smul, taylorDifferential_apply_generator]
    have hattach : ({idx α} : Finset ι).attach = {⟨idx α, Finset.mem_singleton_self _⟩} := by
      ext ⟨x, hx⟩; simp [Finset.mem_singleton.mp hx]
    dsimp only
    rw [hattach, Finset.sum_singleton]
    have hsup1 : ({idx α} : Finset ι).sup m = m (idx α) := Finset.sup_singleton
    have her : ({idx α} : Finset ι).erase (idx α) = ∅ := Finset.erase_singleton (idx α)
    have hsup2 : (({idx α} : Finset ι).erase (idx α)).sup m = 0 := by
      rw [her, Finset.sup_empty]; rfl
    have hgen : (⟨({idx α} : Finset ι).erase (idx α), by simp⟩ :
        {B : Finset ι // B.card = 0}) = ⟨∅, Finset.card_empty⟩ := Subtype.ext her
    rw [hsup1, hsup2, tsub_zero, taylorSign_singleton, pow_zero, hgen, smul_smul,
      monomial_mul_monomial, mul_one, add_comm (α.1 - m (idx α)),
      finsupp_add_tsub_cancel_of_le V (hidx α)]
  · rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      taylorDifferential_zero_comp_taylorAugmentation, ModuleCat.hom_zero, LinearMap.zero_apply]

section Homotopy

private noncomputable def taylorHomogPart [Fintype ι] (m : ι → (V →₀ ℕ))
    (s : ℕ) (β : V →₀ ℕ) (x : taylorTerm V R ι s) : taylorTerm V R ι s := by
  classical
  exact ∑ A : {A : Finset ι // A.card = s},
    if A.1.sup m ≤ β then
      monomial (β - A.1.sup m) ((x A).coeff (β - A.1.sup m)) • TauCeti.mvPolyFreeGenerator V R A
    else 0

private lemma taylorHomogPart_apply [Fintype ι] (m : ι → (V →₀ ℕ)) (s : ℕ)
    (β : V →₀ ℕ) (x : taylorTerm V R ι s) (A : {A : Finset ι // A.card = s}) :
    (taylorHomogPart V R m s β x) A =
      if A.1.sup m ≤ β then monomial (β - A.1.sup m) ((x A).coeff (β - A.1.sup m)) else 0 := by
  classical
  rw [taylorHomogPart, finset_sum_apply_component, Finset.sum_eq_single A]
  · split_ifs
    · rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
        DirectSum.of_eq_same, smul_eq_mul, mul_one]
    · rfl
  · intro A' _ hne
    split_ifs
    · rw [DirectSum.smul_apply, TauCeti.mvPolyFreeGenerator_eq_lof, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]
    · rfl
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ A))

private lemma taylorHomogPart_zero [Fintype ι] (m : ι → (V →₀ ℕ)) (s : ℕ)
    (β : V →₀ ℕ) :
    taylorHomogPart V R m s β (0 : taylorTerm V R ι s) = 0 := by
  refine DFinsupp.ext fun A ↦ ?_
  rw [taylorHomogPart_apply, DFinsupp.zero_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply, monomial_zero, ite_self]

private lemma sum_taylorHomogPart_eq [Fintype ι] (m : ι → (V →₀ ℕ)) (s : ℕ)
    (x : taylorTerm V R ι s) :
    ∃ M : Finset (V →₀ ℕ), ∑ β ∈ M, taylorHomogPart V R m s β x = x := by
  classical
  let M : Finset (V →₀ ℕ) :=
    (Finset.univ : Finset {A : Finset ι // A.card = s}).biUnion fun A ↦
      (x A).support.image fun γ ↦ γ + A.1.sup m
  refine ⟨M, DFinsupp.ext fun A ↦ ?_⟩
  rw [finset_sum_apply_component]; simp_rw [taylorHomogPart_apply]
  rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem _ (Finset.mem_univ A))]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    conv_rhs => rw [(x A).as_sum]
    exact Finset.sum_congr rfl fun γ _ ↦ by rw [ite_eq_left le_add_self, add_tsub_cancel_right]
  · intro β _ hnot; split_ifs with hle
    · by_cases hc : (x A).coeff (β - A.1.sup m) = 0
      · rw [hc, monomial_zero]
      · exfalso; apply hnot; rw [Finset.mem_image]
        exact ⟨β - A.1.sup m, mem_support_iff.mpr hc,
          by rw [add_comm, finsupp_add_tsub_cancel_of_le V hle]⟩
    · rfl

private lemma coeff_mul_monomial_of_le (p : MvPolynomial V R) {α β γ : V →₀ ℕ}
    (hαβ : α ≤ β) (hαγ : α ≤ γ) (c : R) :
    (p * monomial (β - α) c).coeff (γ - α) = if β ≤ γ then p.coeff (γ - β) * c else 0 := by
  classical
  by_cases hβγ : β ≤ γ
  · rw [ite_eq_left hβγ, ← finsupp_tsub_add_tsub_cancel V hαβ hβγ, coeff_mul,
      Finset.sum_eq_single ((γ - β), (β - α))]
    · rw [coeff_monomial, ite_eq_left rfl]
    · rintro ⟨u, v⟩ huv hne; rw [Finset.mem_antidiagonal] at huv
      by_cases hv : v = β - α
      · subst hv; exact False.elim (hne (Prod.ext (add_right_cancel huv) rfl))
      · rw [coeff_monomial, ite_eq_right (Ne.symm hv), mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  · rw [ite_eq_right hβγ, coeff_mul]; refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    by_cases hv : uv.2 = β - α
    · exfalso; apply hβγ; intro v
      have h1 := congrArg (fun f : V →₀ ℕ ↦ f v) huv
      have h2 := congrArg (fun f : V →₀ ℕ ↦ f v) hv
      simp only [Finsupp.add_apply, Finsupp.tsub_apply] at h1 h2
      have := hαβ v; have := hαγ v; omega
    · rw [coeff_monomial, ite_eq_right (Ne.symm hv), mul_zero]

private lemma taylorDifferential_apply_component_univ [Fintype ι] [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) (s : ℕ) (x : taylorTerm V R ι (s + 1))
    (B : {B : Finset ι // B.card = s}) :
    ((taylorDifferential V R m s).hom x) B =
      ∑ A : {A : Finset ι // A.card = s + 1},
        x A * ((taylorDifferential V R m s).hom (TauCeti.mvPolyFreeGenerator V R A)) B := by
  conv_lhs => rw [directSum_eq_sum_univ V R x, map_sum]
  rw [finset_sum_apply_component]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [LinearMap.map_smul, DirectSum.smul_apply, smul_eq_mul]

private lemma taylorDifferential_taylorHomogPart [Fintype ι] [LinearOrder ι] (m : ι → (V →₀ ℕ))
    (s : ℕ) (β : V →₀ ℕ) (x : taylorTerm V R ι (s + 1)) :
    taylorHomogPart V R m s β ((taylorDifferential V R m s).hom x) =
      (taylorDifferential V R m s).hom (taylorHomogPart V R m (s + 1) β x) := by
  classical
  refine DFinsupp.ext fun B ↦ ?_; rw [taylorHomogPart_apply]
  have hR : ((taylorDifferential V R m s).hom (taylorHomogPart V R m (s + 1) β x)) B =
      ∑ A : {A : Finset ι // A.card = s + 1}, if A.1.sup m ≤ β then
        monomial (β - A.1.sup m) ((x A).coeff (β - A.1.sup m)) *
          ((taylorDifferential V R m s).hom (TauCeti.mvPolyFreeGenerator V R A)) B
      else 0 := by
    rw [taylorHomogPart, map_sum, finset_sum_apply_component]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs
    · rw [LinearMap.map_smul, DirectSum.smul_apply, smul_eq_mul]
    · simp
  rw [hR]
  by_cases hB : B.1.sup m ≤ β
  · rw [ite_eq_left hB, taylorDifferential_apply_component_univ V R m s x B, coeff_sum,
      map_sum (monomial (β - B.1.sup m))]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases her : ∃ a ∈ A.1, A.1.erase a = B.1
    · obtain ⟨a, ha, hAB⟩ := her
      have hBA_le : B.1.sup m ≤ A.1.sup m := hAB ▸ Finset.sup_mono (Finset.erase_subset _ _)
      rw [taylorDifferential_apply_generator_component_of_erase V R m A B ha hAB,
        coeff_mul_monomial_of_le V R (x A) hBA_le hB ((-1 : R) ^ taylorSign A.1 a)]
      split_ifs with hAβ
      · rw [monomial_mul_monomial, finsupp_tsub_add_tsub_cancel V hBA_le hAβ]
      · simp
    · push Not at her
      rw [taylorDifferential_apply_generator_component_of_not_erase V R m A B her]
      split_ifs <;> simp
  · rw [ite_eq_right hB]; symm; refine Finset.sum_eq_zero fun A _ ↦ ?_; split_ifs with hAβ
    · have hno : ∀ a ∈ A.1, A.1.erase a ≠ B.1 := fun a _ hAB ↦
        hB ((hAB ▸ Finset.sup_mono (Finset.erase_subset a A.1)).trans hAβ)
      rw [taylorDifferential_apply_generator_component_of_not_erase V R m A B hno, mul_zero]
    · rfl

private lemma sum_subtype_insert_split {M : Type*} [AddCommMonoid M]
    [Fintype ι] [LinearOrder ι] {s : ℕ} (Sβ C : Finset ι) {i₀ : ι} (hi₀_mem : i₀ ∈ Sβ)
    (hi₀C : i₀ ∈ C) (hC_sub : C ⊆ Sβ) (C₀ : {B : Finset ι // B.card = s})
    (hC₀_eq : C₀.1 = C.erase i₀) (g : {A : Finset ι // A.card = s + 1} → M)
    (hg : ∀ A, ¬ (A.1 ⊆ Sβ ∧ ∃ a ∈ A.1, A.1.erase a = C₀.1) → g A = 0) :
    (∑ A : {A : Finset ι // A.card = s + 1}, g A) =
      g ⟨insert i₀ C₀.1, card_insert_eq C₀.2 (by rw [hC₀_eq]; exact Finset.notMem_erase i₀ C)⟩ +
        ∑ a ∈ (Sβ \ C).attach,
          g ⟨insert a.1 C₀.1, card_insert_eq C₀.2 (fun h ↦ (Finset.mem_sdiff.mp a.2).2
            (by rw [hC₀_eq] at h; exact Finset.erase_subset i₀ C h))⟩ := by
  classical
  have hC₀_sub : C₀.1 ⊆ Sβ := by rw [hC₀_eq]; exact (Finset.erase_subset i₀ C).trans hC_sub
  have hi₀_not_C₀ : i₀ ∉ C₀.1 := by rw [hC₀_eq]; exact Finset.notMem_erase i₀ C
  let P : {A : Finset ι // A.card = s + 1} → Prop :=
    fun A ↦ A.1 ⊆ Sβ ∧ ∃ a ∈ A.1, A.1.erase a = C₀.1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hzero : ∑ A ∈ Finset.univ.filter (fun A ↦ ¬ P A), g A = 0 :=
    Finset.sum_eq_zero fun A hA ↦ hg A (Finset.mem_filter.mp hA).2
  rw [hzero, add_zero]
  have hbij : (∑ A ∈ Finset.univ.filter P, g A) =
      ∑ a ∈ (Sβ \ C₀.1).attach,
        g ⟨insert a.1 C₀.1, card_insert_eq C₀.2 (Finset.mem_sdiff.mp a.2).2⟩ := by
    symm
    refine Finset.sum_bij (fun a _ ↦
        ⟨insert a.1 C₀.1, card_insert_eq C₀.2 (Finset.mem_sdiff.mp a.2).2⟩) ?_ ?_ ?_ ?_
    · intro a _; have ha := Finset.mem_sdiff.mp a.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.insert_subset_iff.mpr ⟨ha.1, hC₀_sub⟩,
        a.1, Finset.mem_insert_self _ _, Finset.erase_insert ha.2⟩
    · intro a₁ _ a₂ _ heq
      have heq1 : insert a₁.1 C₀.1 = insert a₂.1 C₀.1 := congrArg Subtype.val heq
      have hmem : a₁.1 ∈ insert a₂.1 C₀.1 := heq1 ▸ Finset.mem_insert_self a₁.1 C₀.1
      exact Subtype.ext ((Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp a₁.2).2)
    · intro A hA; obtain ⟨_, hA_sub, a, haA, hAa⟩ := Finset.mem_filter.mp hA
      refine ⟨⟨a, Finset.mem_sdiff.mpr ⟨hA_sub haA, hAa ▸ Finset.notMem_erase a A.1⟩⟩,
        Finset.mem_attach _ _, Subtype.ext (by dsimp only; rw [← hAa, Finset.insert_erase haA])⟩
    · intro _ _; rfl
  rw [hbij]
  have hi₀_sdiff : i₀ ∈ Sβ \ C₀.1 := Finset.mem_sdiff.mpr ⟨hi₀_mem, hi₀_not_C₀⟩
  let i₀' : ↥(Sβ \ C₀.1) := ⟨i₀, hi₀_sdiff⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_attach (Sβ \ C₀.1) i₀')]
  congr 1
  symm
  refine Finset.sum_bij (fun a _ ↦ ⟨a.1, by
      have ha := Finset.mem_sdiff.mp a.2
      refine Finset.mem_sdiff.mpr ⟨ha.1, fun h ↦ ha.2 ?_⟩
      rw [hC₀_eq] at h; exact Finset.erase_subset i₀ C h⟩) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_sdiff.mp a.2).2 (congrArg Subtype.val heq ▸ hi₀C),
        Finset.mem_attach _ _⟩
  · intro a₁ _ a₂ _ heq
    exact Subtype.ext (congrArg (Subtype.val : ↥(Sβ \ C₀.1) → ι) heq)
  · intro a ha
    obtain ⟨hne, _⟩ := Finset.mem_erase.mp ha
    have ha' := Finset.mem_sdiff.mp a.2
    have hne' : a.1 ≠ i₀ := fun h ↦ hne (Subtype.ext h)
    have ha_not_C : a.1 ∉ C := fun hmem ↦ by
      rcases eq_or_ne a.1 i₀ with rfl | hne''
      · exact hne' rfl
      · have hmem_er : a.1 ∈ C.erase i₀ := Finset.mem_erase.mpr ⟨hne'', hmem⟩
        rw [← hC₀_eq] at hmem_er; exact ha'.2 hmem_er
    exact ⟨⟨a.1, Finset.mem_sdiff.mpr ⟨ha'.1, ha_not_C⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  · intro _ _; rfl

private lemma exact_taylorDifferential_succ_homog [Finite ι] [LinearOrder ι]
    (m : ι → (V →₀ ℕ)) (s : ℕ) (β : V →₀ ℕ) (x : taylorTerm V R ι (s + 1))
    (hxβ : (taylorDifferential V R m s).hom
      (let _ : Fintype ι := Fintype.ofFinite ι; taylorHomogPart V R m (s + 1) β x) = 0) :
    ∃ yβ : taylorTerm V R ι (s + 2),
      (taylorDifferential V R m (s + 1)).hom yβ =
        (let _ : Fintype ι := Fintype.ofFinite ι; taylorHomogPart V R m (s + 1) β x) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let xβ := taylorHomogPart V R m (s + 1) β x
  let c : {A : Finset ι // A.card = s + 1} → R := fun A ↦ (x A).coeff (β - A.1.sup m)
  let Sβ : Finset ι := Finset.univ.filter (fun i ↦ m i ≤ β)
  have hsub_iff : ∀ A : Finset ι, A ⊆ Sβ ↔ A.sup m ≤ β := fun A ↦ by
    simp only [Sβ, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.sup_le_iff]
  have hxβ_apply : ∀ A, xβ A = if A.1 ⊆ Sβ then monomial (β - A.1.sup m) (c A) else 0 := fun A ↦ by
    rw [taylorHomogPart_apply]
    by_cases hA : A.1 ⊆ Sβ
    · rw [ite_eq_left hA, ite_eq_left ((hsub_iff A.1).mp hA)]
    · rw [ite_eq_right hA, ite_eq_right (fun hle ↦ hA ((hsub_iff A.1).mpr hle))]
  have hxβ_coeff : ∀ A, A.1 ⊆ Sβ → (xβ A).coeff (β - A.1.sup m) = c A := fun A hA ↦ by
    rw [hxβ_apply A, ite_eq_left hA, coeff_monomial, ite_eq_left rfl]
  by_cases hS : Sβ.Nonempty
  · let i₀ := Sβ.min' hS
    have hi₀_mem : i₀ ∈ Sβ := Finset.min'_mem Sβ hS
    have hi₀_min : ∀ i ∈ Sβ, i₀ ≤ i := fun i hi ↦ Finset.min'_le Sβ i hi
    let yβ : taylorTerm V R ι (s + 2) := ∑ A : {A : Finset ι // A.card = s + 1},
      if hA : A.1 ⊆ Sβ ∧ i₀ ∉ A.1 then monomial (β - (insert i₀ A.1).sup m) (c A) •
        TauCeti.mvPolyFreeGenerator V R ⟨insert i₀ A.1, card_insert_eq A.2 hA.2⟩ else 0
    refine ⟨yβ, DFinsupp.ext fun C ↦ ?_⟩
    have hdiff_C : ((taylorDifferential V R m (s + 1)).hom yβ) C =
        ∑ A : {A : Finset ι // A.card = s + 1}, if hA : A.1 ⊆ Sβ ∧ i₀ ∉ A.1 then
          monomial (β - (insert i₀ A.1).sup m) (c A) * ((taylorDifferential V R m (s + 1)).hom
            (TauCeti.mvPolyFreeGenerator V R ⟨insert i₀ A.1, card_insert_eq A.2 hA.2⟩)) C
        else 0 := by
      dsimp only [yβ]; rw [map_sum, finset_sum_apply_component]
      refine Finset.sum_congr rfl fun A _ ↦ ?_; split_ifs
      · rw [LinearMap.map_smul, DirectSum.smul_apply, smul_eq_mul]
      · simp
    rw [hdiff_C, hxβ_apply C]
    by_cases hC_sub : C.1 ⊆ Sβ
    · rw [ite_eq_left hC_sub]
      by_cases hi₀C : i₀ ∈ C.1
      · let C₀ : {B : Finset ι // B.card = s} := ⟨C.1.erase i₀, card_erase_eq C.2 hi₀C⟩
        have hC₀_sub : C₀.1 ⊆ Sβ := (Finset.erase_subset i₀ C.1).trans hC_sub
        have hC₀_sup : C₀.1.sup m ≤ β := (hsub_iff C₀.1).mp hC₀_sub
        have hi₀_not_C₀ : i₀ ∉ C₀.1 := Finset.notMem_erase i₀ C.1
        have hC_eq : C.1 = insert i₀ C₀.1 := (Finset.insert_erase hi₀C).symm
        have hdxβ_C₀ : (((taylorDifferential V R m s).hom xβ) C₀).coeff (β - C₀.1.sup m) = 0 := by
          simpa using congrArg (fun z : taylorTerm V R ι s ↦ (z C₀).coeff (β - C₀.1.sup m)) hxβ
        rw [taylorDifferential_apply_component_univ V R m s xβ C₀, coeff_sum] at hdxβ_C₀
        let g₁ : {A : Finset ι // A.card = s + 1} → R := fun A ↦
          (xβ A * ((taylorDifferential V R m s).hom (TauCeti.mvPolyFreeGenerator V R A)) C₀).coeff
            (β - C₀.1.sup m)
        have hsum₁ := sum_subtype_insert_split Sβ C.1 hi₀_mem hi₀C hC_sub C₀ rfl g₁ fun A hnot ↦ by
          dsimp only [g₁]; by_cases hA_sub : A.1 ⊆ Sβ
          · have hno : ∀ a ∈ A.1, A.1.erase a ≠ C₀.1 := fun a ha heq ↦ hnot ⟨hA_sub, ⟨a, ha, heq⟩⟩
            rw [taylorDifferential_apply_generator_component_of_not_erase V R m A C₀ hno, mul_zero,
              AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          · rw [hxβ_apply A, ite_eq_right hA_sub, zero_mul, AddMonoidAlgebra.coeff_zero,
              Finsupp.zero_apply]
        have hC_term : g₁ ⟨insert i₀ C₀.1, card_insert_eq C₀.2 hi₀_not_C₀⟩ = c C := by
          have hC_sub_eq : (⟨insert i₀ C₀.1, card_insert_eq C₀.2 hi₀_not_C₀⟩ :
              {A : Finset ι // A.card = s + 1}) = C := Subtype.ext hC_eq.symm
          rw [hC_sub_eq]; dsimp only [g₁]
          rw [taylorDifferential_apply_generator_component_of_erase V R m C C₀ hi₀C rfl,
            coeff_mul_monomial_of_le V R (xβ C)
              (Finset.sup_mono (Finset.erase_subset i₀ C.1)) hC₀_sup ((-1 : R) ^ taylorSign C.1 i₀),
            ite_eq_left ((hsub_iff C.1).mp hC_sub), hxβ_coeff C hC_sub,
            taylorSign_eq_zero_of_min C.1 (fun x hx ↦ hi₀_min x (hC_sub hx)), pow_zero, mul_one]
        have hsum₁_val : ∀ a : {a // a ∈ Sβ \ C.1}, g₁ ⟨insert a.1 C₀.1, card_insert_eq C₀.2
            (fun h ↦ (Finset.mem_sdiff.mp a.2).2 (Finset.erase_subset i₀ C.1 h))⟩ =
            (-1 : R) ^ taylorSign (insert a.1 C₀.1) a.1 * c ⟨insert a.1 C₀.1, card_insert_eq C₀.2
              (fun h ↦ (Finset.mem_sdiff.mp a.2).2 (Finset.erase_subset i₀ C.1 h))⟩ := fun a ↦ by
          have ha := Finset.mem_sdiff.mp a.2
          have ha_not_C₀ : a.1 ∉ C₀.1 := fun h ↦ ha.2 (Finset.erase_subset i₀ C.1 h)
          let B : {A : Finset ι // A.card = s + 1} :=
            ⟨insert a.1 C₀.1, card_insert_eq C₀.2 ha_not_C₀⟩
          have hB_sub : B.1 ⊆ Sβ := Finset.insert_subset_iff.mpr ⟨ha.1, hC₀_sub⟩
          dsimp only [g₁]
          rw [taylorDifferential_apply_generator_component_of_erase V R m B C₀
            (Finset.mem_insert_self _ _) (Finset.erase_insert ha_not_C₀),
            coeff_mul_monomial_of_le V R (xβ B) (Finset.sup_mono (Finset.subset_insert _ _))
              hC₀_sup ((-1 : R) ^ taylorSign B.1 a.1),
            ite_eq_left ((hsub_iff B.1).mp hB_sub), hxβ_coeff B hB_sub, mul_comm]
        rw [hsum₁, hC_term] at hdxβ_C₀; simp_rw [hsum₁_val] at hdxβ_C₀
        have hneg_sum : ∑ a ∈ (Sβ \ C.1).attach, -((-1 : R) ^ taylorSign (insert a.1 C₀.1) a.1 *
            c ⟨insert a.1 C₀.1, card_insert_eq C₀.2
              (fun h ↦ (Finset.mem_sdiff.mp a.2).2 (Finset.erase_subset i₀ C.1 h))⟩) = c C := by
          rw [Finset.sum_neg_distrib, eq_neg_of_add_eq_zero_right hdxβ_C₀, neg_neg]
        let g₂ : {A : Finset ι // A.card = s + 1} → MvPolynomial V R := fun A ↦
          if hA : A.1 ⊆ Sβ ∧ i₀ ∉ A.1 then monomial (β - (insert i₀ A.1).sup m) (c A) *
            ((taylorDifferential V R m (s + 1)).hom
              (TauCeti.mvPolyFreeGenerator V R ⟨insert i₀ A.1, card_insert_eq A.2 hA.2⟩)) C
          else 0
        have hsum₂ := sum_subtype_insert_split Sβ C.1 hi₀_mem hi₀C hC_sub C₀ rfl g₂ fun A hnot ↦ by
          dsimp only [g₂]; split_ifs with hA
          · have hno : ∀ b ∈ insert i₀ A.1, (insert i₀ A.1).erase b ≠ C.1 := fun b hb heq ↦ by
              have hne : b ≠ i₀ := by
                rintro rfl; rw [Finset.erase_insert hA.2] at heq; exact hA.2 (heq ▸ hi₀C)
              apply hnot; refine ⟨hA.1, b, (Finset.mem_insert.mp hb).resolve_left hne, ?_⟩
              have h1 := Finset.erase_insert_of_ne (a := i₀) (s := A.1) (b := b) hne.symm
              simpa [C₀, h1, Finset.erase_insert (fun h ↦ hA.2 (Finset.erase_subset b A.1 h))] using
                congrArg (fun S : Finset ι ↦ S.erase i₀) heq
            rw [taylorDifferential_apply_generator_component_of_not_erase V R m _ C hno, mul_zero]
          · rfl
        have hi₀_zero : g₂ ⟨insert i₀ C₀.1, card_insert_eq C₀.2 hi₀_not_C₀⟩ = 0 := by
          dsimp only [g₂]; exact dite_eq_right fun h ↦ h.2 (Finset.mem_insert_self i₀ C₀.1)
        have hsum₂_val : ∀ a : {a // a ∈ Sβ \ C.1}, g₂ ⟨insert a.1 C₀.1, card_insert_eq C₀.2
            (fun h ↦ (Finset.mem_sdiff.mp a.2).2 (Finset.erase_subset i₀ C.1 h))⟩ =
            monomial (β - C.1.sup m) (-((-1 : R) ^ taylorSign (insert a.1 C₀.1) a.1 *
              c ⟨insert a.1 C₀.1, card_insert_eq C₀.2 (fun h ↦
                (Finset.mem_sdiff.mp a.2).2 (Finset.erase_subset i₀ C.1 h))⟩)) := fun a ↦ by
          have ha := Finset.mem_sdiff.mp a.2
          have ha_ne_i₀ : a.1 ≠ i₀ := fun h ↦ ha.2 (h ▸ hi₀C)
          have ha_not_C₀ : a.1 ∉ C₀.1 := fun h ↦ ha.2 (Finset.erase_subset i₀ C.1 h)
          have hi₀_not_B : i₀ ∉ insert a.1 C₀.1 := fun h ↦
            (Finset.mem_insert.mp h).elim ha_ne_i₀.symm hi₀_not_C₀
          have hsubB : insert a.1 C₀.1 ⊆ Sβ := Finset.insert_subset_iff.mpr ⟨ha.1, hC₀_sub⟩
          dsimp only [g₂]; rw [dite_eq_left ⟨hsubB, hi₀_not_B⟩]
          have her_a : (insert i₀ (insert a.1 C₀.1)).erase a.1 = C.1 := by
            rw [Finset.insert_comm, Finset.erase_insert
              (fun h ↦ (Finset.mem_insert.mp h).elim ha_ne_i₀ ha_not_C₀), ← hC_eq]
          rw [taylorDifferential_apply_generator_component_of_erase V R m _ C
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) her_a, monomial_mul_monomial]
          dsimp only
          have hle1 : C.1.sup m ≤ (insert i₀ (insert a.1 C₀.1)).sup m := Finset.sup_mono
            (Finset.subset_iff.mpr fun _ hz ↦ Finset.erase_subset _ _ (her_a.symm ▸ hz))
          rw [finsupp_tsub_add_tsub_cancel V hle1
            ((hsub_iff _).mp (Finset.insert_subset_iff.mpr ⟨hi₀_mem, hsubB⟩)),
            taylorSign_insert_of_lt (insert a.1 C₀.1) hi₀_not_B
              (lt_of_le_of_ne (hi₀_min a.1 ha.1) ha_ne_i₀.symm),
            pow_succ, mul_neg_one, mul_comm, neg_mul]
        change ∑ A, g₂ A = monomial (β - C.1.sup m) (c C)
        rw [hsum₂, hi₀_zero, zero_add]; simp_rw [hsum₂_val]
        rw [← map_sum (monomial (β - C.1.sup m)), hneg_sum]
      · rw [Finset.sum_eq_single C]
        · rw [dite_eq_left ⟨hC_sub, hi₀C⟩,
            taylorDifferential_apply_generator_component_of_erase V R m _ C
              (Finset.mem_insert_self i₀ C.1) (Finset.erase_insert hi₀C)]
          dsimp only
          have hsign0 : taylorSign (insert i₀ C.1) i₀ = 0 :=
            taylorSign_eq_zero_of_min (insert i₀ C.1) fun x hx ↦
              hi₀_min x ((Finset.insert_subset_iff.mpr ⟨hi₀_mem, hC_sub⟩) hx)
          rw [hsign0, pow_zero, monomial_mul_monomial, mul_one,
            finsupp_tsub_add_tsub_cancel V (Finset.sup_mono (Finset.subset_insert i₀ C.1))
              ((hsub_iff _).mp (Finset.insert_subset_iff.mpr ⟨hi₀_mem, hC_sub⟩))]
        · intro A _ hne; split_ifs with hA
          · have hno : ∀ b ∈ insert i₀ A.1, (insert i₀ A.1).erase b ≠ C.1 := fun b _ heq ↦ by
              by_cases hbi₀ : b = i₀
              · rw [hbi₀, Finset.erase_insert hA.2] at heq; exact hne (Subtype.ext heq)
              · apply hi₀C; rw [← heq]
                exact Finset.mem_erase.mpr ⟨Ne.symm hbi₀, Finset.mem_insert_self i₀ A.1⟩
            rw [taylorDifferential_apply_generator_component_of_not_erase V R m _ C hno, mul_zero]
          · rfl
        · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ C))
    · rw [ite_eq_right hC_sub]; refine Finset.sum_eq_zero fun A _ ↦ ?_; split_ifs with hA
      · have hno : ∀ b ∈ insert i₀ A.1, (insert i₀ A.1).erase b ≠ C.1 := fun b _ heq ↦ hC_sub
          (heq ▸ (Finset.erase_subset b _).trans (Finset.insert_subset_iff.mpr ⟨hi₀_mem, hA.1⟩))
        rw [taylorDifferential_apply_generator_component_of_not_erase V R m _ C hno, mul_zero]
      · rfl
  · refine ⟨0, ?_⟩
    rw [map_zero]; symm; refine DFinsupp.ext fun A ↦ ?_; rw [taylorHomogPart_apply]
    have hnot : ¬ A.1.sup m ≤ β := fun hle ↦ by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [A.2]; omega : 0 < A.1.card)
      exact hS ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, (Finset.le_sup ha).trans hle⟩⟩
    rw [ite_eq_right hnot, DFinsupp.zero_apply]

end Homotopy

/-- Exactness of the Taylor complex at positive homological degree `s + 1`. -/
theorem exact_taylorDifferential_succ [Finite ι] [LinearOrder ι] (m : ι → (V →₀ ℕ)) (s : ℕ) :
    Function.Exact (taylorDifferential V R m (s + 1)).hom (taylorDifferential V R m s).hom := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [LinearMap.exact_iff]; refine le_antisymm ?_ ?_
  · intro x hx; rw [LinearMap.mem_ker] at hx
    obtain ⟨M, hM⟩ := sum_taylorHomogPart_eq V R m (s + 1) x
    have hy : ∀ β : V →₀ ℕ, ∃ yβ : taylorTerm V R ι (s + 2),
        (taylorDifferential V R m (s + 1)).hom yβ = taylorHomogPart V R m (s + 1) β x := fun β ↦
      exact_taylorDifferential_succ_homog V R m s β x
        (by rw [← taylorDifferential_taylorHomogPart, hx, taylorHomogPart_zero])
    choose yβ hyβ using hy
    refine ⟨∑ β ∈ M, yβ β, ?_⟩; rw [map_sum]; simp_rw [hyβ]; exact hM
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
      taylorDifferential_comp_taylorDifferential, ModuleCat.hom_zero, LinearMap.zero_apply]

end Differentials

section ProjectiveResolution

variable (V : Type uV) (R : Type uR) [CommRing R] {ι : Type 0} [Finite ι] [LinearOrder ι]
  (m : ι → (V →₀ ℕ))

/-- The explicit Taylor projective resolution of `R[V] ⧸ (monomial (m i) 1 | i ∈ ι)` in
`ModuleCat (MvPolynomial V R)`. -/
noncomputable def taylorProjectiveResolution :
    CategoryTheory.ProjectiveResolution
      (TauCeti.mvPolyQuotientModule (Ideal.span (Set.range fun i : ι ↦ monomial (m i) (1 : R)))) :=
  let K := ChainComplex.of (fun s ↦ taylorTerm V R ι s) (fun s ↦ taylorDifferential V R m s)
    (taylorDifferential_comp_taylorDifferential V R m)
  have hd0 : K.d 1 0 = taylorDifferential V R m 0 := ChainComplex.of_d _ _ 0
  { complex := K
    projective := fun s ↦ by
      dsimp only [K, ChainComplex.of_X]
      rw [taylorTerm_def, TauCeti.mvPolyFreeModule_def]
      exact ModuleCat.projective_of_categoryTheory_projective _
    π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨taylorAugmentation V R m,
      by rw [hd0]; exact taylorDifferential_zero_comp_taylorAugmentation V R m⟩
    quasiIso := by
      refine ⟨?_⟩; rintro (_ | s)
      · rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · have hpi0 : (((ChainComplex.toSingle₀Equiv K _).symm ⟨taylorAugmentation V R m,
              by rw [hd0]; exact taylorDifferential_zero_comp_taylorAugmentation V R m⟩).f 0) =
              taylorAugmentation V R m := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
          refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr ?_⟩
          · rw [ShortComplex.moduleCat_exact_iff]; intro x hx
            dsimp at hx; rw [hpi0] at hx
            obtain ⟨y, hy⟩ := (exact_taylorDifferential_zero V R m x).mp hx
            exact ⟨y, (congrArg (fun (φ : K.X 1 ⟶ K.X 0) ↦ φ.hom y) hd0).trans hy⟩
          · dsimp; rw [hpi0]; exact taylorAugmentation_surjective V R m
        all_goals rfl
      · rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
          HomologicalComplex.exactAt_iff' _ (s + 2) (s + 1) s (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        intro x hx
        have hds : K.d (s + 1) s = taylorDifferential V R m s := ChainComplex.of_d _ _ s
        have hds1 : K.d (s + 2) (s + 1) = taylorDifferential V R m (s + 1) :=
          ChainComplex.of_d _ _ (s + 1)
        dsimp at hx; rw [hds] at hx
        obtain ⟨y, hy⟩ := (exact_taylorDifferential_succ V R m s x).mp hx
        exact ⟨y, (congrArg (fun (φ : K.X (s + 2) ⟶ K.X (s + 1)) ↦ φ.hom y) hds1).trans hy⟩ }

/-- The `s`-th term of `(taylorProjectiveResolution V R m).complex` is `taylorTerm V R ι s`. -/
@[simp]
theorem taylorProjectiveResolution_complex_X (s : ℕ) :
    (taylorProjectiveResolution V R m).complex.X s = taylorTerm V R ι s := rfl

/-- The `(s + 1, s)`-differential of `(taylorProjectiveResolution V R m).complex` is
`taylorDifferential V R m s`. -/
@[simp]
theorem taylorProjectiveResolution_complex_d (s : ℕ) :
    (taylorProjectiveResolution V R m).complex.d (s + 1) s = taylorDifferential V R m s :=
  ChainComplex.of_d _ _ s

/-- The degree-`0` augmentation of `taylorProjectiveResolution V R m` is
`taylorAugmentation V R m`. -/
@[simp]
theorem taylorProjectiveResolution_π_f_zero :
    (taylorProjectiveResolution V R m).π.f 0 = taylorAugmentation V R m :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

end ProjectiveResolution

end TaylorComplex

/-! ### 2. Cover-Free Monomial Ideals and Set-Family Bridge -/

section CoverFreeIdeals

section Core

variable {V R : Type*} [Finite V] [CommSemiring R]

/-- A monomial ideal `I : Ideal (MvPolynomial V R)` is `r`-cover-free if no minimal monomial
exponent `α ∈ minimalMonomialFinset I` is dominated by the coordinatewise maximum `ℬ.sup id` of
at most `r` other minimal monomial exponents `ℬ`. -/
def IsCoverFreeMonomialIdeal (r : ℕ) (I : Ideal (MvPolynomial V R)) : Prop :=
  IsMonomialIdeal I ∧
    ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
      (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card ≤ r → ¬ α ≤ ℬ.sup id

/-- Definitional unfolding of `MvPolynomial.IsCoverFreeMonomialIdeal`. -/
theorem isCoverFreeMonomialIdeal_def (r : ℕ) (I : Ideal (MvPolynomial V R)) :
    IsCoverFreeMonomialIdeal r I =
      (IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
          (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card ≤ r → ¬ α ≤ ℬ.sup id) := rfl

/-- Characterization of `MvPolynomial.IsCoverFreeMonomialIdeal`. -/
@[grind =]
theorem isCoverFreeMonomialIdeal_iff {r : ℕ} {I : Ideal (MvPolynomial V R)} :
    IsCoverFreeMonomialIdeal r I ↔
      IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
          (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card ≤ r → ¬ α ≤ ℬ.sup id :=
  Iff.rfl

/-- Characterization of `MvPolynomial.IsCoverFreeMonomialIdeal` using `Finset.erase`. -/
theorem isCoverFreeMonomialIdeal_iff_erase [DecidableEq V] {r : ℕ}
    {I : Ideal (MvPolynomial V R)} :
    IsCoverFreeMonomialIdeal r I ↔
      IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ ⊆ (minimalMonomialFinset I).erase α,
          ℬ.card ≤ r → ¬ α ≤ ℬ.sup id := by
  rw [isCoverFreeMonomialIdeal_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun α _ ↦ forall_congr' fun ℬ ↦ ?_
  have hsub : (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) ↔
      ℬ ⊆ (minimalMonomialFinset I).erase α := by
    simp [Finset.subset_iff, Finset.mem_erase, and_comm]
  rw [hsub]

/-- If `I` is `r₂`-cover-free and `r₁ ≤ r₂`, then `I` is `r₁`-cover-free. -/
theorem IsCoverFreeMonomialIdeal.mono_left {r₁ r₂ : ℕ} {I : Ideal (MvPolynomial V R)}
    (hI : IsCoverFreeMonomialIdeal r₂ I) (hr : r₁ ≤ r₂) :
    IsCoverFreeMonomialIdeal r₁ I :=
  ⟨hI.1, fun α hα ℬ hℬ hcard ↦ hI.2 α hα ℬ hℬ (hcard.trans hr)⟩

/-- Every minimal monomial exponent of a cover-free monomial ideal is nonzero. -/
theorem IsCoverFreeMonomialIdeal.ne_zero_of_mem {r : ℕ} {I : Ideal (MvPolynomial V R)}
    (hI : IsCoverFreeMonomialIdeal r I) {α : V →₀ ℕ} (hα : α ∈ minimalMonomialFinset I) :
    α ≠ 0 := by
  intro h0; subst h0
  refine hI.2 0 hα ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _)) (Nat.zero_le r) ?_
  rw [Finset.sup_empty]; exact le_rfl

/-- Over `[Nontrivial R]`, the zero ideal `⊥` is `r`-cover-free for every `r`. -/
theorem isCoverFreeMonomialIdeal_bot [Nontrivial R] (r : ℕ) :
    IsCoverFreeMonomialIdeal r (⊥ : Ideal (MvPolynomial V R)) := by
  refine ⟨isMonomialIdeal_bot, fun α hα ↦ ?_⟩
  rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff] at hα
  have hmem := hα.prop
  rw [monomialUpperSet_bot] at hmem
  exact False.elim (UpperSet.notMem_top hmem)

/-- The unit ideal `⊤` is never `r`-cover-free. -/
theorem not_isCoverFreeMonomialIdeal_top (r : ℕ) :
    ¬ IsCoverFreeMonomialIdeal r (⊤ : Ideal (MvPolynomial V R)) := by
  intro htop
  have h0 : (0 : V →₀ ℕ) ∈ minimalMonomialFinset (⊤ : Ideal (MvPolynomial V R)) := by
    rw [mem_minimalMonomialFinset_iff, mem_minimalMonomialExponents_iff]
    exact ⟨mem_monomialUpperSet_iff.mpr Submodule.mem_top,
      fun β _ hle ↦ le_zero_iff.mp hle ▸ le_rfl⟩
  exact htop.ne_zero_of_mem h0 rfl

private lemma finset_exists_superset_card_eq {α : Type*} {ℬ U : Finset α}
    {r : ℕ} (hsub : ℬ ⊆ U) (hcard : ℬ.card ≤ r) (hr : r ≤ U.card) :
    ∃ ℬ' ⊆ U, ℬ ⊆ ℬ' ∧ ℬ'.card = r := by
  classical
  have hsdiff : r - ℬ.card ≤ (U \ ℬ).card := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq hsdiff
  have hdisj : Disjoint ℬ T := Disjoint.mono_right hTU _root_.disjoint_sdiff_self_right
  refine ⟨ℬ ∪ T, Finset.union_subset hsub (hTU.trans Finset.sdiff_subset),
    Finset.subset_union_left, by rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega⟩

/-- Exact-cardinality characterization: when `r + 1 ≤ (minimalMonomialFinset I).card`,
`IsCoverFreeMonomialIdeal r I` is equivalent to restricting `ℬ.card = r`. -/
theorem isCoverFreeMonomialIdeal_iff_exact {r : ℕ} {I : Ideal (MvPolynomial V R)}
    (hr : r + 1 ≤ (minimalMonomialFinset I).card) :
    IsCoverFreeMonomialIdeal r I ↔
      IsMonomialIdeal I ∧
        ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
          (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = r → ¬ α ≤ ℬ.sup id := by
  classical
  refine ⟨fun h ↦ ⟨h.1, fun α hα ℬ hℬ hcard ↦ h.2 α hα ℬ hℬ hcard.le⟩,
    fun ⟨hmon, hex⟩ ↦ ⟨hmon, fun α hα ℬ hℬ hcard hle ↦ ?_⟩⟩
  have hsub : ℬ ⊆ (minimalMonomialFinset I).erase α := fun β hβ ↦
    Finset.mem_erase.mpr ⟨(hℬ β hβ).2, (hℬ β hβ).1⟩
  have hUcard : r ≤ ((minimalMonomialFinset I).erase α).card := by
    rw [Finset.card_erase_of_mem hα]; omega
  obtain ⟨ℬ', hℬ'U, hℬℬ', hℬ'card⟩ := finset_exists_superset_card_eq hsub hcard hUcard
  exact hex α hα ℬ' (fun β hβ ↦ let h := Finset.mem_erase.mp (hℬ'U hβ); ⟨h.2, h.1⟩)
    hℬ'card (hle.trans (Finset.sup_mono hℬℬ'))

end Core

section SetFamilyBridge

private noncomputable def indicatorExp {V : Type*} (b : Finset V) : V →₀ ℕ := by
  classical exact b.sum fun v ↦ Finsupp.single v 1

private lemma indicatorExp_support {V : Type*} (b : Finset V) : (indicatorExp b).support = b := by
  classical exact support_finset_sum_single_one b

private lemma indicatorExp_injective {V : Type*} : Function.Injective (indicatorExp (V := V)) := by
  intro b₁ b₂ h; have hs := congrArg Finsupp.support h
  rwa [indicatorExp_support, indicatorExp_support] at hs

private lemma indicatorExp_le_iff {V : Type*} {b₁ b₂ : Finset V} :
    indicatorExp b₁ ≤ indicatorExp b₂ ↔ b₁ ⊆ b₂ := by
  classical rw [indicatorExp, finset_sum_single_one_le_iff, indicatorExp_support, Finset.coe_subset]

private lemma indicatorExp_biUnion_eq_sup {V : Type*} [DecidableEq V] (ℬ : Finset (Finset V)) :
    indicatorExp (ℬ.biUnion id) = ℬ.sup indicatorExp := by
  classical
  induction ℬ using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, Finset.sup_empty]; ext v; simp [indicatorExp]; rfl
  | insert b ℬ' hb ih =>
      rw [Finset.biUnion_insert, Finset.sup_insert, id_eq, ← ih]
      ext v; simp only [indicatorExp, Finsupp.sup_apply]
      have happly (s : Finset V) :
          (s.sum fun w ↦ Finsupp.single w 1) v = if v ∈ s then 1 else 0 := by
        rw [Finset.sum_apply']; by_cases hv : v ∈ s
        · rw [ite_eq_left hv, Finset.sum_eq_single v]
          · simp
          · intro w _ hwv; simp [hwv]
          · exact fun hnot ↦ False.elim (hnot hv)
        · rw [ite_eq_right hv, Finset.sum_eq_zero]
          exact fun w hw ↦ by simp [show w ≠ v from fun h ↦ hv (h ▸ hw)]
      rw [happly, happly, happly]
      by_cases h1 : v ∈ b <;> by_cases h2 : v ∈ ℬ'.biUnion id <;> simp [h1, h2]

variable {V R : Type*} [Finite V] [CommSemiring R] [Nontrivial R]

/-- For a `⊆`-antichain `B : Finset (Finset V)` over `[Nontrivial R]`, the minimal monomial
finset of `Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))` is the image of `B` under
indicator exponent vectors `b ↦ ∑ v ∈ b, Finsupp.single v 1`. -/
theorem minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain [DecidableEq V]
    (B : Finset (Finset V)) (hB : IsAntichain (· ⊆ ·) (B : Set (Finset V))) :
    minimalMonomialFinset (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))) =
      B.image (fun b ↦ b.sum fun v ↦ Finsupp.single v 1) := by
  classical
  let I : Ideal (MvPolynomial V R) := Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))
  have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image _).isMonomialIdeal
  have hspan : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) ''
      (indicatorExp '' (B : Set (Finset V)))) := by
    dsimp only [I]; congr 1; ext p; simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨b, hb, hbp⟩ ↦ ⟨indicatorExp b, ⟨b, hb, rfl⟩,
        hbp ▸ (squarefreeMonomial_eq_monomial R b).symm⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hbp⟩ ↦ ⟨b, hb, hbp ▸ squarefreeMonomial_eq_monomial R b⟩⟩
  have hanti : IsAntichain (· ≤ ·) (indicatorExp '' (B : Set (Finset V))) := by
    rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne hle
    exact hne (congrArg indicatorExp (by
      by_contra hne_b; exact hB hb₁ hb₂ hne_b (indicatorExp_le_iff.mp hle)))
  have heq := (hI_mon.eq_minimalMonomialExponents_iff).mpr ⟨hanti, hspan⟩
  ext α
  rw [mem_minimalMonomialFinset_iff, ← heq, Set.mem_image, Finset.mem_image]
  exact exists_congr fun b ↦ and_congr_left fun _ ↦ Iff.rfl

/-- Over `[Nontrivial R]`, the minimal monomial finset of the squarefree monomial ideal generated by
a `⊆`-antichain `B` has cardinality `B.card`. -/
theorem card_minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain (B : Finset (Finset V))
    (hB : IsAntichain (· ⊆ ·) (B : Set (Finset V))) :
    (minimalMonomialFinset (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V))))).card =
      B.card := by
  classical
  rw [minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B hB]
  exact Finset.card_image_of_injective B indicatorExp_injective

/-- Set-family bridge for `⊆`-antichains: over `[Nontrivial R]`, the squarefree monomial ideal
generated by a `⊆`-antichain `B` is `r`-cover-free iff `B` is an `r`-cover-free set family. -/
theorem isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff (r : ℕ) (B : Finset (Finset V))
    (hB : IsAntichain (· ⊆ ·) (B : Set (Finset V))) :
    IsCoverFreeMonomialIdeal r (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))) ↔
      B.IsCoverFree r := by
  classical
  let I : Ideal (MvPolynomial V R) := Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))
  have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image _).isMonomialIdeal
  have hmin : minimalMonomialFinset I = B.image indicatorExp :=
    minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B hB
  rw [isCoverFreeMonomialIdeal_iff, Finset.isCoverFree_iff]
  refine ⟨fun ⟨_, hcf⟩ ↦ ⟨fun a ha ↦ ?_, fun a ha ℬ hℬsub hcard hcov ↦ ?_⟩,
    fun ⟨_, hcf⟩ ↦ ⟨hI_mon, fun α hα ℬ hℬmem hcard hle ↦ ?_⟩⟩
  · have hIcf : IsCoverFreeMonomialIdeal r I := isCoverFreeMonomialIdeal_iff.mpr ⟨hI_mon, hcf⟩
    have ha_ne := hIcf.ne_zero_of_mem (hmin ▸ Finset.mem_image_of_mem _ ha)
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact ha_ne (by ext v; simp [indicatorExp])
  · have hℬ_mem : ∀ β ∈ ℬ.image indicatorExp,
        β ∈ minimalMonomialFinset I ∧ β ≠ indicatorExp a := fun β hβ ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hβ; have hb' := Finset.mem_erase.mp (hℬsub hb)
      exact ⟨hmin ▸ Finset.mem_image_of_mem _ hb'.2, fun heq ↦ hb'.1 (indicatorExp_injective heq)⟩
    have hle : indicatorExp a ≤ (ℬ.image indicatorExp).sup id := by
      rw [Finset.sup_image, Function.comp_def]
      simpa only [id_eq, ← indicatorExp_biUnion_eq_sup] using indicatorExp_le_iff.mpr hcov
    exact hcf (indicatorExp a) (hmin ▸ Finset.mem_image_of_mem _ ha) (ℬ.image indicatorExp)
      hℬ_mem (Finset.card_image_le.trans hcard) hle
  · rw [hmin, Finset.mem_image] at hα; obtain ⟨a, ha, rfl⟩ := hα
    let ℬ₀ : Finset (Finset V) := ℬ.image Finsupp.support
    have hℬ_eq : ℬ = ℬ₀.image indicatorExp := by
      ext β; simp only [ℬ₀, Finset.mem_image]; refine ⟨fun hβ ↦ ?_, ?_⟩
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (hmin ▸ (hℬmem β hβ).1)
        exact ⟨b, ⟨indicatorExp b, hβ, indicatorExp_support b⟩, rfl⟩
      · rintro ⟨b, ⟨γ, hγ, hb⟩, rfl⟩
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp (hmin ▸ (hℬmem γ hγ).1)
        rw [indicatorExp_support] at hb; rwa [← hb]
    have hℬ₀_sub : ℬ₀ ⊆ B.erase a := fun b hb ↦ by
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp (hmin ▸ (hℬmem γ hγ).1)
      rw [indicatorExp_support]
      exact Finset.mem_erase.mpr ⟨fun heq ↦ (hℬmem _ hγ).2 (congrArg indicatorExp heq), hc⟩
    have hcov : a ⊆ ℬ₀.biUnion id := by
      rw [← indicatorExp_le_iff, indicatorExp_biUnion_eq_sup]
      simpa only [hℬ_eq, Finset.sup_image, Function.comp_def, id_eq] using hle
    exact hcf a ha ℬ₀ hℬ₀_sub (Finset.card_image_le.trans hcard) hcov

/-- Set-family bridge for `k`-uniform families: over `[Nontrivial R]`, any `k`-uniform family
`B : Finset (Finset V)` gives an `r`-cover-free monomial ideal iff `B` is `r`-cover-free. -/
theorem isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq (r k : ℕ)
    (B : Finset (Finset V)) (hk : ∀ b ∈ B, b.card = k) :
    IsCoverFreeMonomialIdeal r (Ideal.span (squarefreeMonomial R '' (B : Set (Finset V)))) ↔
      B.IsCoverFree r :=
  isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff r B fun b₁ hb₁ b₂ hb₂ hne hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hk b₁ hb₁, hk b₂ hb₂]))

/-- General squarefree monomial ideal equivalence: over `[Nontrivial R]`, any squarefree monomial
ideal `I` is `r`-cover-free iff `(minimalMonomialFinset I).image Finsupp.support` is
`r`-cover-free. -/
theorem IsSquarefreeMonomialIdeal.isCoverFreeMonomialIdeal_iff [DecidableEq V]
    {I : Ideal (MvPolynomial V R)} (hI : IsSquarefreeMonomialIdeal I) (r : ℕ) :
    IsCoverFreeMonomialIdeal r I ↔
      ((minimalMonomialFinset I).image Finsupp.support).IsCoverFree r := by
  classical
  obtain ⟨s, hs⟩ := isSquarefreeMonomialIdeal_iff.mp hI
  have hI_mon : IsMonomialIdeal I := hI.isMonomialIdeal
  have hspan_mon : I = Ideal.span ((fun α : V →₀ ℕ ↦ monomial α (1 : R)) ''
      (indicatorExp '' s)) := by
    rw [hs]; congr 1; ext p; simp only [Set.mem_image]
    exact ⟨fun ⟨b, hb, hbp⟩ ↦ ⟨indicatorExp b, ⟨b, hb, rfl⟩,
        hbp ▸ (squarefreeMonomial_eq_monomial R b).symm⟩,
      fun ⟨_, ⟨b, hb, rfl⟩, hbp⟩ ↦ ⟨b, hb, hbp ▸ squarefreeMonomial_eq_monomial R b⟩⟩
  have hsub_ind : ∀ α ∈ minimalMonomialFinset I, α = indicatorExp α.support := fun α hα ↦ by
    obtain ⟨b, _, rfl⟩ := IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span hspan_mon
      (mem_minimalMonomialFinset_iff.mp hα)
    rw [indicatorExp_support]
  let B : Finset (Finset V) := (minimalMonomialFinset I).image Finsupp.support
  have hB_anti : IsAntichain (· ⊆ ·) (B : Set (Finset V)) := by
    rintro b₁ hb₁ b₂ hb₂ hne hsub
    obtain ⟨α₁, hα₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨α₂, hα₂, rfl⟩ := Finset.mem_image.mp hb₂
    have hle : α₁ ≤ α₂ := by
      rw [hsub_ind α₁ hα₁, hsub_ind α₂ hα₂]; exact indicatorExp_le_iff.mpr hsub
    exact isAntichain_minimalMonomialExponents I (mem_minimalMonomialFinset_iff.mp hα₁)
      (mem_minimalMonomialFinset_iff.mp hα₂) (fun h ↦ hne (congrArg Finsupp.support h)) hle
  have hI_eq : I = Ideal.span (squarefreeMonomial R '' (B : Set (Finset V))) := by
    conv_lhs => rw [hI_mon.eq_span_minimalMonomialFinset]
    congr 1; ext p; simp only [Set.mem_image, Finset.mem_coe, B, Finset.mem_image]
    refine ⟨fun ⟨α, hα, hp⟩ ↦ ⟨α.support, ⟨α, hα, rfl⟩, ?_⟩,
      fun ⟨b, ⟨α, hα, hb⟩, hp⟩ ↦ ⟨α, hα, ?_⟩⟩
    · rw [squarefreeMonomial_eq_monomial]; change monomial (indicatorExp α.support) 1 = p
      rwa [← hsub_ind α hα]
    · subst hb; rw [squarefreeMonomial_eq_monomial] at hp
      change monomial (indicatorExp α.support) 1 = p at hp; rwa [← hsub_ind α hα] at hp
  conv_lhs => rw [hI_eq]
  exact isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff r B hB_anti

end SetFamilyBridge

end CoverFreeIdeals

/-! ### 3. Betti Characterization of Cover-Free Monomial Ideals -/

section BettiCharacterization

section Ungraded

private noncomputable def minimalEnum {V k : Type*} [Finite V] [Field k]
    (I : Ideal (MvPolynomial V k)) :
    Fin (minimalMonomialFinset I).card ≃ minimalMonomialFinset I :=
  (minimalMonomialFinset I).equivFin.symm

private noncomputable def minimalExps {V k : Type*} [Finite V] [Field k]
    (I : Ideal (MvPolynomial V k)) (i : Fin (minimalMonomialFinset I).card) : V →₀ ℕ :=
  (minimalEnum I i).1

private lemma ideal_eq_span_minimalExps {V k : Type*} [Finite V] [Field k]
    {I : Ideal (MvPolynomial V k)} (hI : IsMonomialIdeal I) :
    I = Ideal.span (Set.range fun i : Fin (minimalMonomialFinset I).card ↦
      monomial (minimalExps I i) (1 : k)) := by
  conv_lhs => rw [hI.eq_span_minimalMonomialFinset]
  congr 1; ext q; simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
  exact ⟨fun ⟨α, hα, hq⟩ ↦ ⟨(minimalEnum I).symm ⟨α, hα⟩, by simpa [minimalExps] using hq⟩,
    fun ⟨i, hi⟩ ↦ ⟨minimalExps I i, (minimalEnum I i).2, hi⟩⟩

private lemma card_subset_eq_choose (p s : ℕ) :
    Fintype.card {A : Finset (Fin p) // A.card = s} = p.choose s := by
  classical
  have heq : {A : Finset (Fin p) // A.card = s} ≃
      Finset.powersetCard s (Finset.univ : Finset (Fin p)) :=
    { toFun := fun A ↦ ⟨A.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A.1, A.2⟩⟩
      invFun := fun A ↦ ⟨A.1, (Finset.mem_powersetCard.mp A.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma taylorDifferential_comp_eq_zero_iff {V : Type uV} {k : Type uR}
    [Finite V] [Field k] (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    (∀ f : taylorTerm V k (Fin (minimalMonomialFinset I).card) s ⟶
        TauCeti.mvPolyResidueModule V k,
        taylorDifferential V k (minimalExps I) s ≫ f = 0) ↔
      ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
        (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = s → ¬ α ≤ ℬ.sup id := by
  classical
  let e := minimalEnum I
  let m := minimalExps I
  have hm_inj : Function.Injective m := fun i j h ↦ e.injective (Subtype.ext h)
  rw [← TauCeti.forall_comp_freeHomResidue_eq_zero_iff (taylorDifferential V k m s)]
  have hentry : ∀ (A : {A : Finset (Fin (minimalMonomialFinset I).card) // A.card = s + 1})
    (B : {B : Finset (Fin (minimalMonomialFinset I).card) // B.card = s}),
      (MvPolynomial.constantCoeff
          (((taylorDifferential V k m s).hom (DirectSum.lof (MvPolynomial V k) _ _ A 1)) B) ≠ 0) ↔
        ∃ a ∈ A.1, A.1.erase a = B.1 ∧ m a ≤ (A.1.erase a).sup m := by
    intro A B; rw [← TauCeti.mvPolyFreeGenerator_eq_lof]
    by_cases her : ∃ a ∈ A.1, A.1.erase a = B.1
    · obtain ⟨a, ha, hAB⟩ := her
      rw [taylorDifferential_apply_generator_component_of_erase V k m A B ha hAB,
        MvPolynomial.constantCoeff_monomial]
      have hne_sign : ((-1 : k) ^ taylorSign A.1 a) ≠ 0 :=
        pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
      have hsup_eq : A.1.sup m = m a ⊔ (A.1.erase a).sup m := by
        conv_lhs => rw [← Finset.insert_erase ha, Finset.sup_insert]
      have hdiff0 : (A.1.sup m - B.1.sup m = 0) ↔ m a ≤ (A.1.erase a).sup m := by
        rw [tsub_eq_zero_iff_le, ← hAB, hsup_eq, sup_le_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_rfl⟩⟩
      constructor
      · intro hcc; split_ifs at hcc with h0
        · exact ⟨a, ha, hAB, hdiff0.mp h0⟩
        · exact False.elim (hcc rfl)
      · rintro ⟨a', ha', hAB', hle'⟩
        have ha_eq : a' = a := by
          by_contra hne
          have hmem : a ∈ A.1.erase a' := Finset.mem_erase.mpr ⟨Ne.symm hne, ha⟩
          rw [hAB', ← hAB] at hmem; exact Finset.notMem_erase a A.1 hmem
        subst ha_eq; rw [ite_eq_left (hdiff0.mpr hle')]; exact hne_sign
    · push Not at her
      rw [taylorDifferential_apply_generator_component_of_not_erase V k m A B her, map_zero]
      exact ⟨fun h ↦ False.elim (h rfl), fun ⟨a, ha, hAB, _⟩ ↦ False.elim (her a ha hAB)⟩
  refine ⟨fun hzero α hα ℬ hℬmem hℬcard hle ↦ ?_, fun hcf A B ↦ ?_⟩
  · let a : Fin (minimalMonomialFinset I).card := e.symm ⟨α, hα⟩
    have ha_val : m a = α := by dsimp [m, minimalExps, a, e]; simp
    let A₀ := ℬ.attach.image fun β ↦ e.symm ⟨β.1, (hℬmem β.1 β.2).1⟩
    have ha_not_A₀ : a ∉ A₀ := fun ha_mem ↦ by
      obtain ⟨β, _, heq⟩ := Finset.mem_image.mp ha_mem
      exact (hℬmem β.1 β.2).2 (by simpa [a, e] using congrArg (fun i ↦ (e i).1) heq)
    have hA₀_card : A₀.card = s := by
      rw [← hℬcard, ← Finset.card_attach (s := ℬ)]
      exact Finset.card_image_of_injective _ fun β₁ β₂ h ↦ Subtype.ext
        (by simpa [e] using congrArg (fun i ↦ (e i).1) h)
    let A : {A : Finset (Fin (minimalMonomialFinset I).card) // A.card = s + 1} :=
      ⟨insert a A₀, card_insert_eq hA₀_card ha_not_A₀⟩
    have hsup_eq : A₀.sup m = ℬ.sup id := by
      rw [Finset.sup_image]
      have hcongr : ∀ x ∈ ℬ.attach,
          (m ∘ fun β : ℬ ↦ e.symm ⟨β.1, (hℬmem β.1 β.2).1⟩) x = id x.1 := fun x _ ↦ by
        simp [m, minimalExps, e]
      rw [Finset.sup_congr rfl hcongr, Finset.sup_attach]
    exact ((hentry A ⟨A₀, hA₀_card⟩).mpr ⟨a, Finset.mem_insert_self a A₀,
      Finset.erase_insert ha_not_A₀,
      by rw [Finset.erase_insert ha_not_A₀, ha_val, hsup_eq]; exact hle⟩)
      (hzero A ⟨A₀, hA₀_card⟩)
  · by_contra hcc; obtain ⟨a, ha, _, hle⟩ := (hentry A B).mp hcc
    let ℬ : Finset (V →₀ ℕ) := (A.1.erase a).image m
    have hℬmem : ∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ m a := fun β hβ ↦ by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hβ
      exact ⟨(e b).2, fun h ↦ (Finset.mem_erase.mp hb).1 (hm_inj h)⟩
    have hℬcard : ℬ.card = s := by
      rw [Finset.card_image_of_injective _ hm_inj, card_erase_eq A.2 ha]
    have hsup_eq : ℬ.sup id = (A.1.erase a).sup m := by rw [Finset.sup_image]; rfl
    exact hcf (m a) (e a).2 ℬ hℬmem hℬcard (hsup_eq ▸ hle)

private lemma exists_taylorDifferential_comp_ne_zero_iff {V : Type uV} {k : Type uR}
    [Finite V] [Field k] (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    (∃ f : taylorTerm V k (Fin (minimalMonomialFinset I).card) s ⟶ TauCeti.mvPolyResidueModule V k,
        taylorDifferential V k (minimalExps I) s ≫ f ≠ 0) ↔
      ¬ (∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
        (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = s → ¬ α ≤ ℬ.sup id) := by
  simpa only [not_forall] using not_iff_not.mpr (taylorDifferential_comp_eq_zero_iff I s)

variable {V : Type uV} {k : Type uR} [Finite V] [Field k]

private lemma finite_taylor_hom (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    FiniteDimensional k
      ((taylorProjectiveResolution V k (minimalExps I)).complex.X s ⟶
        TauCeti.mvPolyResidueModule V k) := by
  rw [taylorProjectiveResolution_complex_X, taylorTerm_def]; infer_instance

private lemma finrank_taylor_hom (I : Ideal (MvPolynomial V k)) (s : ℕ) :
    Module.finrank k
        ((taylorProjectiveResolution V k (minimalExps I)).complex.X s ⟶
          TauCeti.mvPolyResidueModule V k) =
      (minimalMonomialFinset I).card.choose s := by
  rw [taylorProjectiveResolution_complex_X, taylorTerm_def,
    TauCeti.finrank_freeHomResidue_eq_card, card_subset_eq_choose]

private lemma mvPolyTotalBetti_quotient_eq_minimalExps {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (s : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s =
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule
        (Ideal.span (Set.range fun i : Fin (minimalMonomialFinset I).card ↦
          monomial (minimalExps I i) (1 : k)))) s :=
  congrArg (fun J ↦ TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule J) s)
    (ideal_eq_span_minimalExps hI)

/-- Universal binomial Betti upper bound: for any monomial ideal `I` with `p` minimal generators,
`mvPolyTotalBetti (mvPolyQuotientModule I) s ≤ p.choose s` for all `s : ℕ`. -/
theorem mvPolyTotalBetti_quotient_le_choose {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (s : ℕ) :
    TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s ≤
      (minimalMonomialFinset I).card.choose s := by
  let R := taylorProjectiveResolution V k (minimalExps I)
  have hle : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule
      (Ideal.span (Set.range fun i : Fin (minimalMonomialFinset I).card ↦
        monomial (minimalExps I i) (1 : k)))) s ≤
      Module.finrank k (R.complex.X s ⟶ TauCeti.mvPolyResidueModule V k) := by
    rw [TauCeti.mvPolyTotalBetti_def]
    exact @TauCeti.finrank_ext_le_finrank_hom _ _ _ k _ _ _ _ _ R s (finite_taylor_hom I s)
  rw [mvPolyTotalBetti_quotient_eq_minimalExps hI s]
  exact hle.trans_eq (finrank_taylor_hom I s)

/-- Total Betti characterization of cover-free monomial ideals across all degrees `s ≤ r`. -/
theorem isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (r : ℕ) :
    IsCoverFreeMonomialIdeal r I ↔
      ∀ s ≤ r, TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s =
        (minimalMonomialFinset I).card.choose s := by
  let R := taylorProjectiveResolution V k (minimalExps I)
  constructor
  · intro hcf s hs
    have hC : ∀ t ≤ r, ∀ α ∈ minimalMonomialFinset I, ∀ ℬ : Finset (V →₀ ℕ),
        (∀ β ∈ ℬ, β ∈ minimalMonomialFinset I ∧ β ≠ α) → ℬ.card = t → ¬ α ≤ ℬ.sup id :=
      fun t ht α hα ℬ hℬ hcard ↦ hcf.2 α hα ℬ hℬ (hcard ▸ ht)
    rw [mvPolyTotalBetti_quotient_eq_minimalExps hI s, TauCeti.mvPolyTotalBetti_def]
    cases s with
    | zero =>
        have h0 := (taylorDifferential_comp_eq_zero_iff I 0).mpr (hC 0 (Nat.zero_le r))
        rw [TauCeti.finrank_ext_eq_finrank_hom_zero_of_differential_comp_eq_zero k R
          (fun f ↦ by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact h0 f),
          finrank_taylor_hom I 0]
    | succ n =>
        have hn1 := (taylorDifferential_comp_eq_zero_iff I (n + 1)).mpr (hC (n + 1) hs)
        have hn := (taylorDifferential_comp_eq_zero_iff I n).mpr (hC n (Nat.le_of_succ_le hs))
        rw [TauCeti.finrank_ext_eq_finrank_hom_succ_of_differential_comp_eq_zero k R n
          (fun f ↦ by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hn1 f)
          (fun g ↦ by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hn g),
          finrank_taylor_hom I (n + 1)]
  · intro hbetti_eq
    refine ⟨hI, fun α hα ℬ hℬ hcard ↦ ?_⟩
    set s := ℬ.card; by_contra hle
    obtain ⟨f, hf⟩ := (exists_taylorDifferential_comp_ne_zero_iff I s).mpr
      fun hall ↦ hall α hα ℬ hℬ rfl hle
    have hlt : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s <
        (minimalMonomialFinset I).card.choose s := by
      rw [mvPolyTotalBetti_quotient_eq_minimalExps hI s, TauCeti.mvPolyTotalBetti_def,
        ← finrank_taylor_hom I s]
      exact @TauCeti.finrank_ext_lt_finrank_hom_of_differential_comp_ne_zero _ _ _ k _ _ _ _ _ R s
        (finite_taylor_hom I s)
        ⟨f, by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hf⟩
    exact hlt.ne (hbetti_eq s hcard)

/-- Single-degree total Betti characterization: when `r + 1 ≤ (minimalMonomialFinset I).card`,
`IsCoverFreeMonomialIdeal r I` is equivalent to
`mvPolyTotalBetti (mvPolyQuotientModule I) r = p.choose r`. -/
theorem isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) {r : ℕ} (hr : r + 1 ≤ (minimalMonomialFinset I).card) :
    IsCoverFreeMonomialIdeal r I ↔
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) r =
        (minimalMonomialFinset I).card.choose r := by
  let R := taylorProjectiveResolution V k (minimalExps I)
  constructor
  · intro hcf; exact (isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq hI r).mp hcf r le_rfl
  · intro hbetti
    rw [isCoverFreeMonomialIdeal_iff_exact hr]; refine ⟨hI, ?_⟩
    by_contra hnot
    obtain ⟨f, hf⟩ := (exists_taylorDifferential_comp_ne_zero_iff I r).mpr hnot
    have hlt : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) r <
        (minimalMonomialFinset I).card.choose r := by
      rw [mvPolyTotalBetti_quotient_eq_minimalExps hI r, TauCeti.mvPolyTotalBetti_def,
        ← finrank_taylor_hom I r]
      exact @TauCeti.finrank_ext_lt_finrank_hom_of_differential_comp_ne_zero _ _ _ k _ _ _ _ _ R r
        (finite_taylor_hom I r)
        ⟨f, by dsimp only [R]; rw [taylorProjectiveResolution_complex_d]; exact hf⟩
    exact hlt.ne hbetti

end Ungraded

section Graded

universe u

variable {V k : Type u} [Finite V] [Field k]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- Graded total Betti characterization across all degrees `s ≤ r`. -/
theorem isCoverFreeMonomialIdeal_iff_forall_polyTotalBetti_eq {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (r : ℕ) :
    IsCoverFreeMonomialIdeal r I ↔
      ∀ s ≤ r, TauCeti.polyTotalBetti
          (TauCeti.quotientIdealObj V k I
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) s =
        (minimalMonomialFinset I).card.choose s := by
  simp_rw [TauCeti.polyTotalBetti_eq_mvPolyTotalBetti]
  exact isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq hI r

/-- Single-degree graded total Betti characterization when
`r + 1 ≤ (minimalMonomialFinset I).card`. -/
theorem isCoverFreeMonomialIdeal_iff_polyTotalBetti_eq_of_le {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) {r : ℕ} (hr : r + 1 ≤ (minimalMonomialFinset I).card) :
    IsCoverFreeMonomialIdeal r I ↔
      TauCeti.polyTotalBetti
          (TauCeti.quotientIdealObj V k I
            (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) r =
        (minimalMonomialFinset I).card.choose r := by
  rw [TauCeti.polyTotalBetti_eq_mvPolyTotalBetti]
  exact isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le hI hr

end Graded

end BettiCharacterization

/-! ### 4. Concrete Non-Vacuity and Sharpness Witness on `MvPolynomial (Fin 6) ℚ` -/

section ConcreteWitness

/-- Concrete non-vacuity and sharpness witness on `MvPolynomial (Fin 6) ℚ`:
for `B = {{0, 1, 4}, {0, 2, 5}, {1, 2, 3}, {3, 4, 5}}` and
`I = Ideal.span (squarefreeMonomial ℚ '' (B : Set _))`, `I` is `2`-cover-free with total Betti
numbers `1, 4, 6` in degrees `0, 1, 2`, whereas `I` is not `3`-cover-free and exhibits the strict
Betti drop `mvPolyTotalBetti (mvPolyQuotientModule I) 3 < 4`. -/
theorem witness_coverFreeMonomialIdeal_finSix_rat :
    let B : Finset (Finset (Fin 6)) := {{0, 1, 4}, {0, 2, 5}, {1, 2, 3}, {3, 4, 5}}
    let I : Ideal (MvPolynomial (Fin 6) ℚ) :=
      Ideal.span (squarefreeMonomial ℚ '' (B : Set (Finset (Fin 6))))
    IsCoverFreeMonomialIdeal 2 I ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 0 = 1 ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 1 = 4 ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 2 = 6 ∧
      ¬ IsCoverFreeMonomialIdeal 3 I ∧
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 3 < 4 := by
  let b₁ : Finset (Fin 6) := {0, 1, 4}
  let b₂ : Finset (Fin 6) := {0, 2, 5}
  let b₃ : Finset (Fin 6) := {1, 2, 3}
  let b₄ : Finset (Fin 6) := {3, 4, 5}
  let B : Finset (Finset (Fin 6)) := {b₁, b₂, b₃, b₄}
  let I : Ideal (MvPolynomial (Fin 6) ℚ) :=
    Ideal.span (squarefreeMonomial ℚ '' (B : Set (Finset (Fin 6))))
  have hI_mon : IsMonomialIdeal I := (isSquarefreeMonomialIdeal_span_image _).isMonomialIdeal
  have hunif : ∀ b ∈ B, b.card = 3 := by
    intro b hb; simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> decide
  have hanti : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin 6))) := fun a ha b hb hne hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hunif a ha, hunif b hb]))
  have hcardB : B.card = 4 := by
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
      Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  have hp : (minimalMonomialFinset I).card = 4 := by
    rw [card_minimalMonomialFinset_span_squarefreeMonomial_of_isAntichain B hanti, hcardB]
  have hinter : ∀ a ∈ B, ∀ b ∈ B, b ≠ a → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne; simp only [B, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
    all_goals first | exact False.elim (hne rfl) | decide
  have hB2 : B.IsCoverFree 2 := by
    rw [Finset.isCoverFree_iff]
    refine ⟨fun a ha ↦ Finset.card_pos.mp (by rw [hunif a ha]; omega),
      fun a ha ℬ hℬ hcard hcov ↦ ?_⟩
    have ha_sub : a ⊆ ℬ.biUnion (fun b ↦ a ∩ b) := fun v hv ↦ by
      obtain ⟨b, hb, hvb⟩ := Finset.mem_biUnion.mp (hcov hv)
      exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_inter.mpr ⟨hv, hvb⟩⟩
    have hle1 : a.card ≤ ∑ b ∈ ℬ, (a ∩ b).card :=
      (Finset.card_le_card ha_sub).trans Finset.card_biUnion_le
    have hle2 : ∑ b ∈ ℬ, (a ∩ b).card ≤ ℬ.card :=
      (Finset.sum_le_sum fun b hb ↦
        let hb' := Finset.mem_erase.mp (hℬ hb); hinter a ha b hb'.2 hb'.1).trans (by simp)
    have hac : a.card = 3 := hunif a ha
    omega
  have hI2 : IsCoverFreeMonomialIdeal 2 I :=
    (isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq 2 3 B hunif).mpr hB2
  have hbetti_eq : ∀ s ≤ 2,
      TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) s = Nat.choose 4 s := fun s hs ↦ by
    have h := (isCoverFreeMonomialIdeal_iff_forall_mvPolyTotalBetti_eq hI_mon 2).mp hI2 s hs
    simpa [hp] using h
  have hnotB3 : ¬ B.IsCoverFree 3 := by
    intro hB3; rw [Finset.isCoverFree_iff] at hB3
    have hb₁B : b₁ ∈ B := by simp [B]
    let ℬ : Finset (Finset (Fin 6)) := {b₂, b₃, b₄}
    have hℬsub : ℬ ⊆ B.erase b₁ := fun x hx ↦ by
      simp only [ℬ, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_erase.mpr ⟨by decide, by simp [B]⟩
    have hℬcard : ℬ.card ≤ 3 := (Finset.card_insert_le _ _).trans (by
      have := Finset.card_insert_le b₃ ({b₄} : Finset (Finset (Fin 6))); simp at this ⊢; omega)
    have hcov : b₁ ⊆ ℬ.biUnion id := fun v hv ↦ by
      fin_cases v <;> simp_all [b₁, b₂, b₃, b₄, ℬ]
    exact hB3.2 b₁ hb₁B ℬ hℬsub hℬcard hcov
  have hnotI3 : ¬ IsCoverFreeMonomialIdeal 3 I := by
    rw [isCoverFreeMonomialIdeal_span_squarefreeMonomial_iff_of_card_eq 3 3 B hunif]; exact hnotB3
  have hb3_le : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 3 ≤ 4 := by
    have hle := mvPolyTotalBetti_quotient_le_choose hI_mon 3; rw [hp] at hle
    exact hle.trans_eq (by decide)
  have hb3_ne : TauCeti.mvPolyTotalBetti (TauCeti.mvPolyQuotientModule I) 3 ≠ 4 := fun heq ↦ by
    apply hnotI3
    rw [isCoverFreeMonomialIdeal_iff_mvPolyTotalBetti_eq_of_le hI_mon (by omega), hp]
    exact heq.trans (by decide)
  exact ⟨hI2, (hbetti_eq 0 (by omega)).trans (by decide),
    (hbetti_eq 1 (by omega)).trans (by decide), (hbetti_eq 2 (by omega)).trans (by decide),
    hnotI3, lt_of_le_of_ne hb3_le hb3_ne⟩

end ConcreteWitness

end MvPolynomial
end
