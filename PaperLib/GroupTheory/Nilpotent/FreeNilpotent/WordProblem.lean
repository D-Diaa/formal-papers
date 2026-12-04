module

public import PaperLib.Computability.EffectiveAlgebra.Presentation
public import PaperLib.GroupTheory.Nilpotent.FreeNilpotent.Basic

/-!
# Solvable Word Problem and Computable Structure of Free Nilpotent Groups

This module establishes **McKinsey's Theorem** for finitely presented residually finite groups
and applies it to free nilpotent groups of finite rank:

1. **McKinsey's Theorem**
   (`PaperLib.PresentedGroup.hasSolvableWordProblem_of_finite_of_residuallyFinite`):
   every finitely presented residually finite group `PresentedGroup rels` over `[Primcodable α]
   [Finite α]` with `rels.Finite` has solvable word problem. By Post's theorem, the word problem is
   c.e. by finite-relator generation (`PresentedGroup.rePred_mk_eq_one_of_finite`), while its
   complement is c.e. by enumerating permutation-table homomorphisms `PresentedGroup rels →*
   Equiv.Perm (Fin m)` encoded in `ℕ × List (List ℕ)`.
2. **Free nilpotent word problem and Mal'cev computable group structure**:
   combining McKinsey's theorem with the finite presentation
   `PaperLib.FreeGroup.simpleNilpotentRelators` and Hirsch's residual finiteness theorem yields
   solvability of the word problem for
   `PresentedGroup (PaperLib.FreeGroup.simpleNilpotentRelators (Fin k) c)`, computability of
   membership in `(⊤ : Subgroup (FreeGroup (Fin k))).lowerCentralSeries c`, and a `Primcodable`
   and `IsComputableGroup` structure on `PaperLib.Group.FreeNilpotent (Fin k) c` with computable
   projection `PaperLib.Group.FreeNilpotent.mk (Fin k) c`.
3. **Obstruction for unsolvable c.e. presentations**: no presentation with unsolvable word problem
   admits an effective encoding making its quotient projection computable, realized by a
   $\Sigma^0_1$ one-one complete c.e. presentation on `FreeGroup ℕ`.

## Main definitions

* `PaperLib.Group.FreeNilpotent.instPrimcodable`,
  `PaperLib.Group.FreeNilpotent.instIsComputableGroup`: Mal'cev effective `Primcodable` and
  `IsComputableGroup` instances on `PaperLib.Group.FreeNilpotent (Fin k) c`.

## Main results

* `PaperLib.PresentedGroup.hasSolvableWordProblem_of_finite_of_residuallyFinite`: McKinsey's
  theorem for finitely presented residually finite groups.
* `PaperLib.PresentedGroup.exists_isComputableGroup_mulEquiv_of_finite_of_residuallyFinite`:
  computable group realization of every finitely presented residually finite group via
  `PresentedGroup.tfae_hasSolvableWordProblem`.
* `PaperLib.PresentedGroup.hasSolvableWordProblem_simpleNilpotentRelators_of_finite`,
  `PaperLib.PresentedGroup.hasSolvableWordProblem_simpleNilpotentRelators`: solvable word problem
  for the finite simple-commutator presentation of `PaperLib.Group.FreeNilpotent`.
* `PaperLib.Group.FreeNilpotent.computablePred_mem_lowerCentralSeries_of_finite`,
  `PaperLib.Group.FreeNilpotent.computablePred_mem_lowerCentralSeries`: decidability of membership
  in `(⊤ : Subgroup (FreeGroup (Fin k))).lowerCentralSeries c`.
* `PaperLib.Group.FreeNilpotent.computable_mk`, `PaperLib.Group.FreeNilpotent.computable_of`,
  `PaperLib.Group.FreeNilpotent.computable_lift`,
  `PaperLib.Group.FreeNilpotent.computablePred_mk_eq_mk`: computable projection, generators,
  universal lift, and decidable word equivalence on `PaperLib.Group.FreeNilpotent (Fin k) c`.
* `PaperLib.PresentedGroup.not_exists_computable_mk_of_not_hasSolvableWordProblem`,
  `PaperLib.PresentedGroup.exists_rePred_not_exists_computable_mk`: non-existence of computable
  quotient projections for presentations with unsolvable word problem.

## References

* J. C. C. McKinsey, *The decision problem for some classes of sentences without quantifiers*,
  J. Symbolic Logic 8 (1943), 61–76. DOI: `10.2307/2268172`.
* W. W. Boone, *The Word Problem*, Ann. of Math. (2) 70 (1959), 207–265.
  DOI: `10.2307/1970103`.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics,
  Springer-Verlag, Berlin, 2001. DOI: `10.1007/978-3-642-61896-3`, ISBN: `978-3-540-41158-1`.
* D. Segal, *Polycyclic Groups*, Cambridge Tracts in Mathematics 82, Cambridge University Press,
  Cambridge, 1983. DOI: `10.1017/cbo9780511565953`, ISBN: `0-521-24146-4`.
* D. J. S. Robinson, *A Course in the Theory of Groups*, 2nd ed., Graduate Texts in Mathematics 80,
  Springer-Verlag, New York, 1996. DOI: `10.1007/978-1-4419-8594-1`, ISBN: `978-0-387-94461-6`.
-/

public section

open Encodable

universe u

namespace PaperLib

/-! ### McKinsey's Theorem via Permutation-Table Enumeration -/

namespace PresentedGroup

section McKinseyHelpers

private def permListApply (L : List ℕ) (j : ℕ) : ℕ :=
  L.getD j 0

private def permListInvApply (m : ℕ) (L : List ℕ) (j : ℕ) : ℕ :=
  (List.range m).foldr (fun x acc ↦ if L.getD x 0 = j then x else acc) 0

private def isPermList (m : ℕ) (L : List ℕ) : Prop :=
  L.length = m ∧ (∀ x < m, L.getD x 0 < m) ∧ ∀ y < m, ∃ x < m, L.getD x 0 = y

private lemma primrec_permListApply : Primrec₂ permListApply :=
  Primrec.list_getD 0

private lemma primrec_permListInvApply :
    Primrec fun p : (ℕ × List ℕ) × ℕ ↦ permListInvApply p.1.1 p.1.2 p.2 := by
  have hcond : PrimrecPred fun q : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) ↦ q.1.1.2.getD q.2.1 0 = q.1.2 :=
    Primrec.eq.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)
  exact (Primrec.list_foldr (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.const 0)
    (Primrec.to₂ <| Primrec.ite hcond (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).of_eq fun _ ↦ rfl

private lemma primrecRel_isPermList : PrimrecRel isPermList := by
  have hlen : PrimrecRel fun (m : ℕ) (L : List ℕ) ↦ L.length = m :=
    Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst
  have hboundAux : PrimrecRel fun (x : ℕ) (p : ℕ × List ℕ) ↦ p.2.getD x 0 < p.1 :=
    Primrec.nat_lt.comp ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
      (Primrec.fst.comp Primrec.snd)
  have hboundPred : PrimrecPred fun p : ℕ × List ℕ ↦ ∀ x < p.1, p.2.getD x 0 < p.1 :=
    ((PrimrecRel.forall_mem_list hboundAux).comp (Primrec.list_range.comp Primrec.fst)
      (Primrec.fst.pair Primrec.snd)).of_eq fun p ↦ by simp
  have hbound : PrimrecRel fun (m : ℕ) (L : List ℕ) ↦ ∀ x < m, L.getD x 0 < m :=
    hboundPred.primrecRel
  have hhitAux : PrimrecRel fun (x : ℕ) (q : (ℕ × List ℕ) × ℕ) ↦ q.1.2.getD x 0 = q.2 :=
    Primrec.eq.comp
      ((Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst)
      (Primrec.snd.comp Primrec.snd)
  have hsurjAuxPred :
      PrimrecPred fun q : ℕ × (ℕ × List ℕ) ↦ ∃ x < q.2.1, q.2.2.getD x 0 = q.1 :=
    ((PrimrecRel.exists_mem_list hhitAux).comp
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.pair Primrec.fst)).of_eq fun q ↦ by simp
  have hsurjAux : PrimrecRel fun (y : ℕ) (p : ℕ × List ℕ) ↦ ∃ x < p.1, p.2.getD x 0 = y :=
    hsurjAuxPred.primrecRel
  have hsurjPred : PrimrecPred fun p : ℕ × List ℕ ↦ ∀ y < p.1, ∃ x < p.1, p.2.getD x 0 = y :=
    ((PrimrecRel.forall_mem_list hsurjAux).comp (Primrec.list_range.comp Primrec.fst)
      (Primrec.fst.pair Primrec.snd)).of_eq fun p ↦ by simp
  have hsurj : PrimrecRel fun (m : ℕ) (L : List ℕ) ↦ ∀ y < m, ∃ x < m, L.getD x 0 = y :=
    hsurjPred.primrecRel
  exact (hlen.and (hbound.and hsurj)).of_eq fun _ ↦ Iff.rfl

private noncomputable def listToPerm {m : ℕ} (L : List ℕ) (hL : isPermList m L) :
    Equiv.Perm (Fin m) :=
  let f : Fin m → Fin m := fun x ↦ ⟨L.getD x.1 0, hL.2.1 x.1 x.2⟩
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨x, hx, hxy⟩ := hL.2.2 y.1 y.2
    exact ⟨⟨x, hx⟩, Fin.ext hxy⟩
  Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma listToPerm_apply {m : ℕ} {L : List ℕ} (hL : isPermList m L) (x : Fin m) :
    (listToPerm L hL x).1 = L.getD x.1 0 := by
  simp [listToPerm]

private lemma foldr_ite_unique {P : ℕ → Prop} [DecidablePred P] (xs : List ℕ) (x₀ : ℕ)
    (hex : ∃ x ∈ xs, P x) (huniq : ∀ x ∈ xs, P x → x = x₀) :
    xs.foldr (fun x acc ↦ if P x then x else acc) 0 = x₀ := by
  induction xs with
  | nil =>
    rcases hex with ⟨_, hmem, _⟩
    simp at hmem
  | cons a tl ih =>
    by_cases ha : P a
    · simp only [List.foldr_cons, ha, ↓reduceIte]
      exact huniq a List.mem_cons_self ha
    · simp only [List.foldr_cons, ha, ↓reduceIte]
      refine ih ?_ fun x hx hpx ↦ huniq x (List.mem_cons_of_mem a hx) hpx
      rcases hex with ⟨x, hx, hpx⟩
      rcases List.mem_cons.mp hx with rfl | hxtl
      · exact (ha hpx).elim
      · exact ⟨x, hxtl, hpx⟩

private lemma permListInvApply_eq_symm {m : ℕ} (σ : Equiv.Perm (Fin m)) {L : List ℕ}
    (hL : ∀ x : Fin m, L.getD x.1 0 = (σ x).1) (y : Fin m) :
    permListInvApply m L y.1 = (σ⁻¹ y).1 := by
  classical
  dsimp only [permListInvApply]
  refine foldr_ite_unique (List.range m) (σ⁻¹ y).1 ?_ ?_
  · refine ⟨(σ⁻¹ y).1, List.mem_range.mpr (σ⁻¹ y).2, ?_⟩
    rw [hL (σ⁻¹ y)]
    simp
  · intro x hx hxeq
    have hxlt : x < m := List.mem_range.mp hx
    have hσ : σ ⟨x, hxlt⟩ = y := Fin.ext (by rw [← hL ⟨x, hxlt⟩]; exact hxeq)
    have hinv := congrArg (σ⁻¹ ·) hσ
    simpa using congrArg Fin.val hinv

private lemma listToPerm_symm_apply {m : ℕ} {L : List ℕ} (hL : isPermList m L) (y : Fin m) :
    ((listToPerm L hL)⁻¹ y).1 = permListInvApply m L y.1 :=
  (permListInvApply_eq_symm (listToPerm L hL) (fun x ↦ (listToPerm_apply hL x).symm) y).symm

private def evalLetterCode {α : Type*} {k : ℕ} (eα : α ≃ Fin k) (m : ℕ)
    (tables : List (List ℕ)) (p : α × Bool) (j : ℕ) : ℕ :=
  let L := tables.getD (eα p.1).1 []
  if p.2 then permListApply L j else permListInvApply m L j

private lemma primrec_evalLetterCode {α : Type*} [Primcodable α] [Finite α] {k : ℕ}
    (eα : α ≃ Fin k) :
    Primrec fun q : (ℕ × List (List ℕ)) × (α × Bool) × ℕ ↦
      evalLetterCode eα q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hidx : Primrec fun a : α ↦ (eα a).1 := Primrec.dom_finite fun a ↦ (eα a).1
  have hL : Primrec fun q : (ℕ × List (List ℕ)) × (α × Bool) × ℕ ↦
      q.1.2.getD (eα q.2.1.1).1 [] :=
    (Primrec.list_getD ([] : List ℕ)).comp (Primrec.snd.comp Primrec.fst)
      (hidx.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
  have happ : Primrec fun q : (ℕ × List (List ℕ)) × (α × Bool) × ℕ ↦
      permListApply (q.1.2.getD (eα q.2.1.1).1 []) q.2.2 :=
    primrec_permListApply.comp hL (Primrec.snd.comp Primrec.snd)
  have hinv : Primrec fun q : (ℕ × List (List ℕ)) × (α × Bool) × ℕ ↦
      permListInvApply q.1.1 (q.1.2.getD (eα q.2.1.1).1 []) q.2.2 :=
    primrec_permListInvApply.comp
      (((Primrec.fst.comp Primrec.fst).pair hL).pair (Primrec.snd.comp Primrec.snd))
  have hcond : PrimrecPred fun q : (ℕ × List (List ℕ)) × (α × Bool) × ℕ ↦ q.2.1.2 = true :=
    Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
  exact (Primrec.ite hcond happ hinv).of_eq fun _ ↦ rfl

private def evalWordCode {α : Type*} [Primcodable α] {k : ℕ} (eα : α ≃ Fin k) (m : ℕ)
    (tables : List (List ℕ)) (w : FreeGroup α) (j : ℕ) : ℕ :=
  w.primToWord.foldr (fun p acc ↦ evalLetterCode eα m tables p acc) j

private lemma primrec_evalWordCode {α : Type*} [Primcodable α] [Finite α] {k : ℕ}
    (eα : α ≃ Fin k) :
    Primrec fun q : (ℕ × List (List ℕ)) × FreeGroup α × ℕ ↦
      evalWordCode eα q.1.1 q.1.2 q.2.1 q.2.2 := by
  have hfold : Primrec fun q : (ℕ × List (List ℕ)) × FreeGroup α × ℕ ↦
      q.2.1.primToWord.foldr (fun p acc ↦ evalLetterCode eα q.1.1 q.1.2 p acc) q.2.2 :=
    Primrec.list_foldr
      (FreeGroup.primrec_primToWord.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
      ((primrec_evalLetterCode eα).comp
        ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  exact hfold

private def witnessesNeOne {α : Type*} [Primcodable α] {k : ℕ} (eα : α ≃ Fin k)
    (relsList : List (FreeGroup α)) (w : FreeGroup α) (c : ℕ × List (List ℕ)) : Prop :=
  c.2.length = k ∧
    (∀ L ∈ c.2, isPermList c.1 L) ∧
    (∀ r ∈ relsList, ∀ j < c.1, evalWordCode eα c.1 c.2 r j = j) ∧
    (∃ j < c.1, evalWordCode eα c.1 c.2 w j ≠ j)

private lemma primrecRel_witnessesNeOne {α : Type*} [Primcodable α] [Finite α] {k : ℕ}
    (eα : α ≃ Fin k) (relsList : List (FreeGroup α)) :
    PrimrecRel (witnessesNeOne eα relsList) := by
  have h1 : PrimrecPred fun p : FreeGroup α × (ℕ × List (List ℕ)) ↦ p.2.2.length = k :=
    Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const k)
  have h2Aux : PrimrecRel fun (L : List ℕ) (p : FreeGroup α × (ℕ × List (List ℕ))) ↦
      isPermList p.2.1 L :=
    primrecRel_isPermList.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst
  have h2 : PrimrecPred fun p : FreeGroup α × (ℕ × List (List ℕ)) ↦
      ∀ L ∈ p.2.2, isPermList p.2.1 L :=
    (PrimrecRel.forall_mem_list h2Aux).comp (Primrec.snd.comp Primrec.snd) Primrec.id
  have hev : PrimrecRel fun (j : ℕ) (q : (FreeGroup α × (ℕ × List (List ℕ))) × FreeGroup α) ↦
      evalWordCode eα q.1.2.1 q.1.2.2 q.2 j = j :=
    Primrec.eq.comp
      ((primrec_evalWordCode eα).comp
        ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.snd.comp Primrec.snd).pair Primrec.fst)))
      Primrec.fst
  have hrelJPred :
      PrimrecPred fun q : FreeGroup α × (FreeGroup α × (ℕ × List (List ℕ))) ↦
        ∀ j < q.2.2.1, evalWordCode eα q.2.2.1 q.2.2.2 q.1 j = j :=
    ((PrimrecRel.forall_mem_list hev).comp
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.pair Primrec.fst)).of_eq fun q ↦ by simp
  have hrelJ : PrimrecRel fun (r : FreeGroup α) (p : FreeGroup α × (ℕ × List (List ℕ))) ↦
      ∀ j < p.2.1, evalWordCode eα p.2.1 p.2.2 r j = j :=
    hrelJPred.primrecRel
  have h3 : PrimrecPred fun p : FreeGroup α × (ℕ × List (List ℕ)) ↦
      ∀ r ∈ relsList, ∀ j < p.2.1, evalWordCode eα p.2.1 p.2.2 r j = j :=
    (PrimrecRel.forall_mem_list hrelJ).comp (Primrec.const relsList) Primrec.id
  have h4Aux : PrimrecRel fun (j : ℕ) (p : FreeGroup α × (ℕ × List (List ℕ))) ↦
      evalWordCode eα p.2.1 p.2.2 p.1 j ≠ j :=
    (Primrec.eq.comp
      ((primrec_evalWordCode eα).comp
        ((Primrec.snd.comp Primrec.snd).pair
          ((Primrec.fst.comp Primrec.snd).pair Primrec.fst)))
      Primrec.fst).not
  have h4 : PrimrecPred fun p : FreeGroup α × (ℕ × List (List ℕ)) ↦
      ∃ j < p.2.1, evalWordCode eα p.2.1 p.2.2 p.1 j ≠ j :=
    ((PrimrecRel.exists_mem_list h4Aux).comp
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) Primrec.id).of_eq fun p ↦ by simp
  exact (h1.and (h2.and (h3.and h4))).of_eq fun _ ↦ Iff.rfl

private lemma evalWordCode_eq_lift {α : Type*} [Primcodable α] {k m : ℕ} (eα : α ≃ Fin k)
    (tables : List (List ℕ)) (f : α → Equiv.Perm (Fin m))
    (hf : ∀ (a : α) (j : Fin m),
      evalLetterCode eα m tables (a, true) j.1 = (f a j).1 ∧
      evalLetterCode eα m tables (a, false) j.1 = ((f a)⁻¹ j).1)
    (u : FreeGroup α) (j : Fin m) :
    evalWordCode eα m tables u j.1 = (FreeGroup.lift f u j).1 := by
  dsimp only [evalWordCode]
  conv_rhs => rw [← FreeGroup.mk_primToWord u, FreeGroup.lift_mk]
  generalize u.primToWord = l
  induction l generalizing j with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨a, b⟩
    simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    have htl : tl.foldr (fun p acc ↦ evalLetterCode eα m tables p acc) j.1 =
        ((List.map (fun x : α × Bool ↦ cond x.2 (f x.1) (f x.1)⁻¹) tl).prod j).1 :=
      ih j
    rw [htl]
    cases b with
    | false =>
      change evalLetterCode eα m tables (a, false) _ =
        ((f a)⁻¹ ((List.map (fun x : α × Bool ↦ cond x.2 (f x.1) (f x.1)⁻¹) tl).prod j)).1
      exact (hf a _).2
    | true =>
      change evalLetterCode eα m tables (a, true) _ =
        ((f a) ((List.map (fun x : α × Bool ↦ cond x.2 (f x.1) (f x.1)⁻¹) tl).prod j)).1
      exact (hf a _).1

private lemma exists_perm_fin_hom_ne_one {G : Type*} [Group G] [Group.ResiduallyFinite G]
    {g : G} (hg : g ≠ 1) :
    ∃ (m : ℕ) (φ : G →* Equiv.Perm (Fin m)), φ g ≠ 1 := by
  classical
  obtain ⟨N, hgN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem g hg
  let Q := G ⧸ N.toSubgroup
  have : Finite Q := Subgroup.finite_quotient_of_finiteIndex
  let m := Nat.card Q
  let e : Q ≃ Fin m := Finite.equivFin Q
  let cHom : Equiv.Perm Q →* Equiv.Perm (Fin m) :=
    { toFun := Equiv.permCongr e
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by ext x; simp }
  let θ : Q →* Equiv.Perm (Fin m) := cHom.comp (MulAction.toPermHom Q Q)
  have hθ_inj : Function.Injective θ := fun a b hab ↦ by
    have hperm : MulAction.toPerm a = MulAction.toPerm b := (Equiv.permCongr e).injective hab
    simpa using DFunLike.congr_fun hperm (1 : Q)
  refine ⟨m, θ.comp (QuotientGroup.mk' N.toSubgroup), fun heq ↦ hgN ?_⟩
  have hq : (QuotientGroup.mk' N.toSubgroup) g = 1 := hθ_inj (heq.trans (map_one θ).symm)
  rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    FiniteIndexNormalSubgroup.mem_toSubgroup_iff] at hq

private lemma mk_ne_one_iff_exists_witnessesNeOne {α : Type*} [Primcodable α] {k : ℕ}
    (eα : α ≃ Fin k) {rels : Set (FreeGroup α)} (relsList : List (FreeGroup α))
    (hrelsList : ∀ r, r ∈ relsList ↔ r ∈ rels)
    [Group.ResiduallyFinite (PresentedGroup rels)] (w : FreeGroup α) :
    PresentedGroup.mk rels w ≠ 1 ↔
      ∃ c : ℕ × List (List ℕ), witnessesNeOne eα relsList w c := by
  constructor
  · intro hw
    obtain ⟨m, φ, hφ⟩ := exists_perm_fin_hom_ne_one hw
    let tables : List (List ℕ) :=
      List.ofFn fun i : Fin k ↦ List.ofFn fun j : Fin m ↦ (φ (PresentedGroup.of (eα.symm i)) j).1
    have htables_len : tables.length = k := List.length_ofFn
    have htables_get : ∀ a : α,
        tables.getD (eα a).1 [] =
          List.ofFn fun j : Fin m ↦ (φ (PresentedGroup.of a) j).1 := fun a ↦ by
      have hidx : (eα a).1 < tables.length := by rw [htables_len]; exact (eα a).2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
      simp [tables, eα.symm_apply_apply]
    have htables_perm : ∀ L ∈ tables, isPermList m L := by
      rintro L hL
      rw [List.mem_ofFn] at hL
      obtain ⟨i, rfl⟩ := hL
      refine ⟨List.length_ofFn, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hx, ↓reduceDIte,
          Option.getD_some]
        exact (φ (PresentedGroup.of (eα.symm i)) ⟨x, hx⟩).2
      · let σ := φ (PresentedGroup.of (eα.symm i))
        refine ⟨(σ⁻¹ ⟨y, hy⟩).1, (σ⁻¹ ⟨y, hy⟩).2, ?_⟩
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, (σ⁻¹ ⟨y, hy⟩).2, ↓reduceDIte,
          Option.getD_some]
        exact congrArg Fin.val (σ.apply_symm_apply ⟨y, hy⟩)
    let f : α → Equiv.Perm (Fin m) := fun a ↦ φ (PresentedGroup.of a)
    have hf_eval : ∀ (a : α) (j : Fin m),
        evalLetterCode eα m tables (a, true) j.1 = (f a j).1 ∧
        evalLetterCode eα m tables (a, false) j.1 = ((f a)⁻¹ j).1 := fun a j ↦ by
      have hL : ∀ x : Fin m, (tables.getD (eα a).1 []).getD x.1 0 = (f a x).1 := fun x ↦ by
        simp only [htables_get a, List.getD_eq_getElem?_getD, List.getElem?_ofFn, x.2, ↓reduceDIte,
          Option.getD_some]
        rfl
      refine ⟨?_, ?_⟩
      · change permListApply (tables.getD (eα a).1 []) j.1 = (f a j).1
        exact hL j
      · change permListInvApply m (tables.getD (eα a).1 []) j.1 = ((f a)⁻¹ j).1
        exact permListInvApply_eq_symm (f a) hL j
    have hcomp : FreeGroup.lift f = φ.comp (PresentedGroup.mk rels) :=
      FreeGroup.ext_hom _ _ fun a ↦ by simp [f, PresentedGroup.of]
    have hrel_eval : ∀ r ∈ relsList, ∀ j < m, evalWordCode eα m tables r j = j := by
      intro r hr j hj
      rw [evalWordCode_eq_lift eα tables f hf_eval r ⟨j, hj⟩, hcomp, MonoidHom.comp_apply,
        PresentedGroup.one_of_mem ((hrelsList r).mp hr), map_one, Equiv.Perm.one_apply]
    have hw_ne : ∃ j < m, evalWordCode eα m tables w j ≠ j := by
      have hne_perm : FreeGroup.lift f w ≠ 1 := by
        rw [hcomp, MonoidHom.comp_apply]
        exact hφ
      by_contra! hall
      apply hne_perm
      ext j
      rw [Equiv.Perm.one_apply]
      exact (evalWordCode_eq_lift eα tables f hf_eval w j).symm.trans (hall j.1 j.2)
    exact ⟨(m, tables), htables_len, htables_perm, hrel_eval, hw_ne⟩
  · rintro ⟨⟨m, tables⟩, hlen, hperm, hrel, ⟨j, hj, hwj⟩⟩
    let σ : Fin k → Equiv.Perm (Fin m) := fun i ↦
      have hi : tables.getD i.1 [] ∈ tables := by
        have hlt : i.1 < tables.length := hlen.symm ▸ i.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      listToPerm (tables.getD i.1 []) (hperm _ hi)
    let f : α → Equiv.Perm (Fin m) := fun a ↦ σ (eα a)
    have hf_eval : ∀ (a : α) (x : Fin m),
        evalLetterCode eα m tables (a, true) x.1 = (f a x).1 ∧
        evalLetterCode eα m tables (a, false) x.1 = ((f a)⁻¹ x).1 := fun a x ↦ by
      have hi : tables.getD (eα a).1 [] ∈ tables := by
        have hlt : (eα a).1 < tables.length := hlen.symm ▸ (eα a).2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      refine ⟨(listToPerm_apply (hperm _ hi) x).symm, ?_⟩
      change permListInvApply m (tables.getD (eα a).1 []) x.1 =
        ((listToPerm (tables.getD (eα a).1 []) (hperm _ hi))⁻¹ x).1
      exact (listToPerm_symm_apply (hperm _ hi) x).symm
    have hrels_sat : ∀ r ∈ rels, FreeGroup.lift f r = 1 := fun r hr ↦ by
      ext x
      rw [Equiv.Perm.one_apply]
      exact (evalWordCode_eq_lift eα tables f hf_eval r x).symm.trans
        (hrel r ((hrelsList r).mpr hr) x.1 x.2)
    let φ : PresentedGroup rels →* Equiv.Perm (Fin m) := PresentedGroup.toGroup hrels_sat
    have hcomp : φ.comp (PresentedGroup.mk rels) = FreeGroup.lift f :=
      FreeGroup.ext_hom _ _ fun a ↦ PresentedGroup.toGroup.of hrels_sat
    intro hmk1
    have h1 : FreeGroup.lift f w = 1 := by
      rw [← hcomp, MonoidHom.comp_apply, hmk1, map_one]
    have hx := congrArg (fun τ : Equiv.Perm (Fin m) ↦ (τ ⟨j, hj⟩).1) h1
    rw [Equiv.Perm.one_apply, ← evalWordCode_eq_lift eα tables f hf_eval w ⟨j, hj⟩] at hx
    exact hwj hx

end McKinseyHelpers

/-- **McKinsey's Theorem**: every finitely presented residually finite group has a solvable word
problem. -/
theorem hasSolvableWordProblem_of_finite_of_residuallyFinite
    {α : Type*} [Primcodable α] [Finite α] {rels : Set (_root_.FreeGroup α)}
    (hrels : rels.Finite) [_root_.Group.ResiduallyFinite (_root_.PresentedGroup rels)] :
    _root_.PresentedGroup.HasSolvableWordProblem rels := by
  classical
  rw [_root_.PresentedGroup.hasSolvableWordProblem_iff,
    ComputablePred.computable_iff_re_compl_re']
  refine ⟨_root_.PresentedGroup.rePred_mk_eq_one_of_finite hrels, ?_⟩
  let eα : α ≃ Fin (Nat.card α) := Finite.equivFin α
  let relsList : List (_root_.FreeGroup α) := hrels.toFinset.toList
  have hrelsList : ∀ r, r ∈ relsList ↔ r ∈ rels := fun r ↦ by
    simp [relsList]
  have hre : REPred fun w : _root_.FreeGroup α ↦
      ∃ c : ℕ × List (List ℕ), witnessesNeOne eα relsList w c :=
    PaperLib.REPred.exists_primcodable (primrecRel_witnessesNeOne eα relsList).computablePred.to_re
  exact hre.of_eq fun w ↦ (mk_ne_one_iff_exists_witnessesNeOne eα relsList hrelsList w).symm

/-- Every finitely presented residually finite group is isomorphic to a computable group `G`
under which the canonical projection is computable. -/
theorem exists_isComputableGroup_mulEquiv_of_finite_of_residuallyFinite
    {α : Type u} [Primcodable α] [Finite α] {rels : Set (_root_.FreeGroup α)}
    (hrels : rels.Finite) [_root_.Group.ResiduallyFinite (_root_.PresentedGroup rels)] :
    ∃ (G : Type u) (_ : Primcodable G) (_ : _root_.Group G) (_ : IsComputableGroup G)
      (Φ : _root_.PresentedGroup rels ≃* G), Computable (Φ ∘ _root_.PresentedGroup.mk rels) :=
  (_root_.PresentedGroup.hasSolvableWordProblem_iff_exists_isComputableGroup_mulEquiv rels).mp
    (hasSolvableWordProblem_of_finite_of_residuallyFinite hrels)

/-- Any finitely generated free nilpotent presentation
`PresentedGroup (PaperLib.FreeGroup.simpleNilpotentRelators α c)` over `[Primcodable α] [Finite α]`
has solvable word problem. -/
theorem hasSolvableWordProblem_simpleNilpotentRelators_of_finite
    {α : Type*} [Primcodable α] [Finite α] (c : ℕ) :
    _root_.PresentedGroup.HasSolvableWordProblem (FreeGroup.simpleNilpotentRelators α c) := by
  have _ : _root_.Group.ResiduallyFinite
      (_root_.PresentedGroup (FreeGroup.simpleNilpotentRelators α c)) :=
    (MulEquiv.residuallyFinite_iff (Group.FreeNilpotent.equivPresentedGroup α c)).mp inferInstance
  exact hasSolvableWordProblem_of_finite_of_residuallyFinite
    (FreeGroup.finite_simpleNilpotentRelators α c)

/-- For every rank `k : ℕ` and class `c : ℕ`, the simple-commutator presentation
`PaperLib.FreeGroup.simpleNilpotentRelators (Fin k) c` has solvable word problem. -/
theorem hasSolvableWordProblem_simpleNilpotentRelators (k c : ℕ) :
    _root_.PresentedGroup.HasSolvableWordProblem (FreeGroup.simpleNilpotentRelators (Fin k) c) :=
  hasSolvableWordProblem_simpleNilpotentRelators_of_finite c

end PresentedGroup

/-! ### Lower Central Membership Decidability and Computable Structure -/

namespace Group.FreeNilpotent

/-- Membership in `(⊤ : Subgroup (FreeGroup α)).lowerCentralSeries c` is a computable predicate
on `FreeGroup α` for any `[Primcodable α] [Finite α]`. -/
theorem computablePred_mem_lowerCentralSeries_of_finite
    {α : Type*} [Primcodable α] [Finite α] (c : ℕ) :
    ComputablePred (· ∈ (⊤ : Subgroup (_root_.FreeGroup α)).lowerCentralSeries c) := by
  rw [← FreeGroup.normalClosure_simpleNilpotentRelators]
  exact (_root_.PresentedGroup.hasSolvableWordProblem_iff_computablePred_normalClosure).mp
    (PresentedGroup.hasSolvableWordProblem_simpleNilpotentRelators_of_finite c)

/-- Membership in `(⊤ : Subgroup (FreeGroup (Fin k))).lowerCentralSeries c` is a computable
predicate on `FreeGroup (Fin k)` for all `k c : ℕ`. -/
theorem computablePred_mem_lowerCentralSeries (k c : ℕ) :
    ComputablePred (· ∈ (⊤ : Subgroup (_root_.FreeGroup (Fin k))).lowerCentralSeries c) :=
  computablePred_mem_lowerCentralSeries_of_finite c

/-- Canonical Mal'cev `Primcodable` encoding of the finite-rank free nilpotent group
`FreeNilpotent (Fin k) c`. -/
@[instance_reducible]
noncomputable instance instPrimcodable (k c : ℕ) :
    Primcodable (FreeNilpotent (Fin k) c) :=
  ((⊤ : Subgroup (_root_.FreeGroup (Fin k))).lowerCentralSeries c).malcevPrimcodable
    (computablePred_mem_lowerCentralSeries k c)

/-- Every finite-rank free nilpotent group `FreeNilpotent (Fin k) c` is a computable group under
its Mal'cev effective encoding. -/
instance instIsComputableGroup (k c : ℕ) :
    IsComputableGroup (FreeNilpotent (Fin k) c) :=
  ((⊤ : Subgroup (_root_.FreeGroup (Fin k))).lowerCentralSeries c).isComputableGroup_quotient
    (computablePred_mem_lowerCentralSeries k c)

/-- The canonical quotient homomorphism `FreeNilpotent.mk (Fin k) c : FreeGroup (Fin k) →*
FreeNilpotent (Fin k) c` is computable. -/
theorem computable_mk (k c : ℕ) : Computable (mk (Fin k) c) := by
  rw [mk_eq_quotientGroup_mk']
  exact ((⊤ : Subgroup (_root_.FreeGroup (Fin k))).lowerCentralSeries c)
    |>.computable_mk'_malcevPrimcodable (computablePred_mem_lowerCentralSeries k c)

/-- The generator insertion `FreeNilpotent.of : Fin k → FreeNilpotent (Fin k) c` is computable. -/
theorem computable_of (k c : ℕ) :
    Computable (of : Fin k → FreeNilpotent (Fin k) c) :=
  ((computable_mk k c).comp _root_.FreeGroup.computable_of).of_eq fun x ↦ mk_of (Fin k) c x

/-- Word equivalence `(u, v) ↦ FreeNilpotent.mk (Fin k) c u = FreeNilpotent.mk (Fin k) c v` is
computable on `FreeGroup (Fin k) × FreeGroup (Fin k)`. -/
theorem computablePred_mk_eq_mk (k c : ℕ) :
    ComputablePred fun p : _root_.FreeGroup (Fin k) × _root_.FreeGroup (Fin k) ↦
      mk (Fin k) c p.1 = mk (Fin k) c p.2 :=
  (((computable_mk k c).comp Computable.fst).computablePred_eq
    ((computable_mk k c).comp Computable.snd)).of_eq fun _ ↦ Iff.rfl

/-- Every homomorphism `FreeNilpotent.lift hG f : FreeNilpotent (Fin k) c →* G` into a computable
group `G` is computable. -/
theorem computable_lift {k c : ℕ} {G : Type*} [Primcodable G] [_root_.Group G] [IsComputableGroup G]
    (hG : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (f : Fin k → G) :
    Computable (lift hG f) := by
  let N := (⊤ : Subgroup (_root_.FreeGroup (Fin k))).lowerCentralSeries c
  have hsec : Computable N.malcevSection :=
    N.computable_malcevSection (computablePred_mem_lowerCentralSeries k c)
  have hf : Computable f := (Primrec.dom_finite f).to_comp
  refine ((_root_.FreeGroup.computable_lift hf).comp hsec).of_eq fun q ↦ ?_
  have hmk : mk (Fin k) c (N.malcevSection q) = q := by
    rw [mk_eq_quotientGroup_mk']
    exact N.mk'_malcevSection q
  conv_rhs => rw [← hmk, lift_mk]

end Group.FreeNilpotent

/-! ### Unsolvable C.E. Presentations and Non-Existence of Computable Projections -/

namespace PresentedGroup

/-- If a presentation `R ⊆ FreeGroup α` over `[Primcodable α]` does not have solvable word problem,
then `PresentedGroup R` admits no `Primcodable` encoding making the canonical projection
`PresentedGroup.mk R` computable. -/
theorem not_exists_computable_mk_of_not_hasSolvableWordProblem {α : Type*} [Primcodable α]
    {R : Set (_root_.FreeGroup α)} (hnot : ¬ _root_.PresentedGroup.HasSolvableWordProblem R) :
    ¬ ∃ (_ : Primcodable (_root_.PresentedGroup R)),
      Computable (_root_.PresentedGroup.mk R) := by
  rintro ⟨instP, hmk⟩
  have hfactor : ComputablePred fun p : _root_.FreeGroup α × _root_.FreeGroup α ↦
      _root_.PresentedGroup.mk R p.1 = _root_.PresentedGroup.mk R p.2 :=
    computablePred_of_computable_quotient_factor hmk fun _ _ ↦ Iff.rfl
  exact hnot (_root_.PresentedGroup.computablePred_mk_eq_mk_iff.mp hfactor)

/-- There exists a c.e. relator set `R ⊆ FreeGroup ℕ` whose normal closure is c.e. yet
non-computable, whose word problem is unsolvable and $\Sigma^0_1$ one-one complete, and whose
quotient `PresentedGroup R` admits no `Primcodable` encoding with computable projection. -/
theorem exists_rePred_not_exists_computable_mk :
    ∃ R : Set (_root_.FreeGroup ℕ),
      REPred (· ∈ R) ∧
      REPred (· ∈ Subgroup.normalClosure R) ∧
      ¬ ComputablePred (· ∈ Subgroup.normalClosure R) ∧
      ¬ _root_.PresentedGroup.HasSolvableWordProblem R ∧
      REPred.IsOneOneComplete (fun w : _root_.FreeGroup ℕ ↦ _root_.PresentedGroup.mk R w = 1) ∧
      ¬ ∃ (_ : Primcodable (_root_.PresentedGroup R)),
        Computable (_root_.PresentedGroup.mk R) := by
  obtain ⟨R, hR, hre, hnot, hcomp1⟩ :=
    _root_.PresentedGroup.exists_rePred_isOneOneComplete_wordProblem
  have hreN : REPred (· ∈ Subgroup.normalClosure R) :=
    hre.of_eq fun _ ↦ _root_.PresentedGroup.mk_eq_one_iff
  have hnotN : ¬ ComputablePred (· ∈ Subgroup.normalClosure R) := fun hcomp ↦
    hnot ((_root_.PresentedGroup.hasSolvableWordProblem_iff_computablePred_normalClosure).mpr hcomp)
  exact ⟨R, hR, hreN, hnotN, hnot, hcomp1,
    not_exists_computable_mk_of_not_hasSolvableWordProblem hnot⟩

end PresentedGroup

example :
    Infinite (Group.FreeNilpotent (Fin 2) 2) ∧
      ¬ IsMulCommutative (Group.FreeNilpotent (Fin 2) 2) ∧
      _root_.Group.nilpotencyClass (Group.FreeNilpotent (Fin 2) 2) = 2 ∧
      _root_.PresentedGroup.HasSolvableWordProblem
        (FreeGroup.simpleNilpotentRelators (Fin 2) 2) ∧
      IsComputableGroup (Group.FreeNilpotent (Fin 2) 2) ∧
      Computable (Group.FreeNilpotent.mk (Fin 2) 2) :=
  ⟨Group.FreeNilpotent.infinite_fin_two_two, Group.FreeNilpotent.not_isMulCommutative_fin_two_two,
    Group.FreeNilpotent.nilpotencyClass_fin_two_two,
    PresentedGroup.hasSolvableWordProblem_simpleNilpotentRelators 2 2,
    Group.FreeNilpotent.instIsComputableGroup 2 2, Group.FreeNilpotent.computable_mk 2 2⟩

example :
    ComputablePred (· ∈ (⊤ : Subgroup (_root_.FreeGroup (Fin 2))).lowerCentralSeries 2) ∧
      Infinite (_root_.PresentedGroup (FreeGroup.simpleNilpotentRelators (Fin 2) 2)) ∧
      ∃ R : Set (_root_.FreeGroup ℕ),
        REPred (· ∈ R) ∧
        REPred (· ∈ Subgroup.normalClosure R) ∧
        ¬ ComputablePred (· ∈ Subgroup.normalClosure R) ∧
        ¬ _root_.PresentedGroup.HasSolvableWordProblem R ∧
        REPred.IsOneOneComplete (fun w : _root_.FreeGroup ℕ ↦ _root_.PresentedGroup.mk R w = 1) ∧
        ¬ ∃ (_ : Primcodable (_root_.PresentedGroup R)),
          Computable (_root_.PresentedGroup.mk R) :=
  ⟨Group.FreeNilpotent.computablePred_mem_lowerCentralSeries 2 2,
    (Group.FreeNilpotent.equivPresentedGroup (Fin 2) 2).toEquiv.infinite_iff.mp
      Group.FreeNilpotent.infinite_fin_two_two,
    PresentedGroup.exists_rePred_not_exists_computable_mk⟩

end PaperLib
