/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

import PaperLib.Algebra.QuantumGroup.Yangian.Bialgebra
public import PaperLib.Algebra.QuantumGroup.Yangian.Monomials
import PaperLib.Meta.Megatheorem

/-!
# Levendorskii's PBW Basis Theorem, Rank-One Isomorphism, and Verma Nonvanishing

This file states Levendorskii's Poincaré–Birkhoff–Witt basis theorem
(`PaperLib.Yangian.levendorskii_pbw`) for `Yangian A d` over any finite-type Cartan matrix `A`
(`hA : A.IsFiniteCartan`) with nonzero symmetrizing scalars `d` (`hd : ∀ i, d i ≠ 0`,
`hsym : ∀ i j, d i * A i j = d j * A j i`), proves unconditional existence of admissible root words
and degree partitions (`PaperLib.Yangian.exists_rootWord_and_degPartition`), and derives its
canonical structural and representation-theoretic corollaries:
* the `ℂ`-basis `PaperLib.Yangian.pbwBasis` of ordered PBW monomials in any fixed linear order on
  `PbwGenIndex (PosRoot A) ι`,
* injectivity `PaperLib.Yangian.embedSl2_injective` of `Yangian.embedSl2` and the resulting
  `ℂ`-algebra isomorphism `PaperLib.Yangian.embedSl2Equiv : YangianSl2 ≃ₐ[ℂ] subalgebraYi A d i`
  identifying the rank-one vertex subalgebra $Y_i \subseteq Y(\mathfrak{g})$ with
  $Y(\mathfrak{sl}_2)$,
* nonvanishing `PaperLib.Yangian.one_notMem_vermaLeftIdeal` and `PaperLib.Yangian.vermaGen_ne_zero`
  of all Verma modules `VermaModule A d μ` (via `PaperLib.Yangian.levendorskii_pbw`), together with
  simplicity and highest-weight structure of `IrreducibleQuot A d μ` for every weight family
  `μ : ι → ℕ → ℂ`.

Base cases under standard Lean axioms (`Yangian.pbwBasisOfIsEmpty`,
`Yangian.sl2OrderedPbwSpan_eq_top`) and standard Lean axioms sharpness counterexamples refuting PBW
linear independence and Verma nonvanishing without `hsym`
(`Yangian.not_linearIndependent_pbwMonomial_a2_nonsymmetrizing`,
`Yangian.vermaGen_eq_zero_a2_nonsymmetrizing`) live in
`PaperLib.Algebra.QuantumGroup.Yangian.Monomials`.

## Main definitions

* `PaperLib.Yangian.pbwBasis`: canonical `Module.Basis` of `Yangian A d` indexed by ordered PBW
  monomials.
* `PaperLib.Yangian.embedSl2Equiv`: `ℂ`-algebra isomorphism
  $Y(\mathfrak{sl}_2) \simeq_{\mathbb{C}} Y_i$.

## Main results

* `PaperLib.Yangian.levendorskii_pbw`: Levendorskii's PBW basis theorem for `Yangian A d`.
* `PaperLib.Yangian.exists_rootWord_and_degPartition`: unconditional existence (under standard Lean
  axioms) of admissible root words and degree partitions for any finite-type Cartan matrix.
* `PaperLib.Yangian.embedSl2_injective`: injectivity of the rank-one vertex embedding `embedSl2`.
* `PaperLib.Yangian.one_notMem_vermaLeftIdeal`, `PaperLib.Yangian.vermaGen_ne_zero`,
  `PaperLib.Yangian.isSimpleModule_irreducibleQuot_of_symm`,
  `PaperLib.Yangian.isHighestWeightModule_irreducibleQuot_of_symm`: Verma nonvanishing and
  existence of simple highest-weight quotients $L(\mu)$ for all weights $\mu$ (via
  `PaperLib.Yangian.levendorskii_pbw`).

## References

* S. Z. Levendorskii, *On PBW bases for Yangians*, Lett. Math. Phys. (1993),
  DOI: `10.1007/bf00739587`.
* A. Molev, *Yangians and Classical Lie Algebras*, Mathematical Surveys and Monographs **143**,
  American Mathematical Society, Providence, RI, 2007 (DOI: `10.1090/surv/143`), Theorem 2.13.2.
* V. G. Drinfeld, *A new realization of Yangians and quantized affine algebras*, Soviet Math. Dokl.
  **36** (1988), 212–216.
* V. Chari and A. Pressley, *A Guide to Quantum Groups*, Cambridge University Press, Cambridge,
  1994.
-/

public section

namespace PaperLib.Yangian

open Matrix _root_.Yangian

/-! ### Levendorskii's PBW Basis Theorem -/

/-- Levendorskii's Poincaré–Birkhoff–Witt theorem (S. Z. Levendorskii, "On PBW bases for Yangians",
Lett. Math. Phys., 1993, DOI: `10.1007/bf00739587`; A. Molev, *Yangians and Classical Lie
Algebras*, AMS, Math. Surv. Monogr. 143, 2007, DOI: `10.1090/surv/143`, Thm. 2.13.2): for any
finite-type Cartan matrix `A`, nonzero symmetrizing scalars `d`
(`∀ i j, d i * A i j = d j * A j i`), admissible simple-root bracket decompositions `wPos, wNeg`
of each positive root `α : PosRoot A`, degree partitions `Lpos, Lneg` of total degree `r`, and
linear order on `PbwGenIndex (PosRoot A) ι`, the ordered PBW monomials `pbwMonomial` form a
`ℂ`-basis of `Yangian A d`, and the pure `.xPos` (resp. `.xNeg`) ordered PBW monomials span
`subPos A d` (resp. `subNeg A d`). -/
megatheorem levendorskii_pbw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ))
    [LinearOrder (PbwGenIndex (PosRoot A) ι)]
    {wPos wNeg : PosRoot A → List ι}
    (hwPos : ∀ α, IsRootWord A α.1 (wPos α))
    (hwNeg : ∀ α, IsRootWord A α.1 (wNeg α))
    {Lpos Lneg : PosRoot A → ℕ → List (ι × ℕ)}
    (hLpos : ∀ α r, (Lpos α r).map Prod.fst = wPos α ∧ ((Lpos α r).map Prod.snd).sum = r)
    (hLneg : ∀ α r, (Lneg α r).map Prod.fst = wNeg α ∧ ((Lneg α r).map Prod.snd).sum = r) :
    LinearIndependent ℂ (pbwMonomial A d Lpos Lneg) ∧
    Submodule.span ℂ (Set.range (pbwMonomial A d Lpos Lneg)) = ⊤ ∧
    (subPos A d).toSubmodule =
      Submodule.span ℂ {y | ∃ m : PbwGenIndex (PosRoot A) ι →₀ ℕ,
        (∀ g ∈ m.support, ∃ α s, g = .xPos α s) ∧ y = pbwMonomial A d Lpos Lneg m} ∧
    (subNeg A d).toSubmodule =
      Submodule.span ℂ {y | ∃ m : PbwGenIndex (PosRoot A) ι →₀ ℕ,
        (∀ g ∈ m.support, ∃ α s, g = .xNeg α s) ∧ y = pbwMonomial A d Lpos Lneg m}

/-- Canonical `ℂ`-basis of `Yangian A d` consisting of ordered PBW monomials
`pbwMonomial A d Lpos Lneg`. -/
@[megatheorem_corollary]
noncomputable def pbwBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ))
    [LinearOrder (PbwGenIndex (PosRoot A) ι)]
    {wPos wNeg : PosRoot A → List ι}
    (hwPos : ∀ α, IsRootWord A α.1 (wPos α))
    (hwNeg : ∀ α, IsRootWord A α.1 (wNeg α))
    {Lpos Lneg : PosRoot A → ℕ → List (ι × ℕ)}
    (hLpos : ∀ α r, (Lpos α r).map Prod.fst = wPos α ∧ ((Lpos α r).map Prod.snd).sum = r)
    (hLneg : ∀ α r, (Lneg α r).map Prod.fst = wNeg α ∧ ((Lneg α r).map Prod.snd).sum = r) :
    Module.Basis (PbwGenIndex (PosRoot A) ι →₀ ℕ) ℂ (Yangian A d) :=
  let h := levendorskii_pbw hA hd hsym hwPos hwNeg hLpos hLneg
  Module.Basis.mk h.1 (le_of_eq h.2.1.symm)

@[simp, megatheorem_corollary]
theorem coe_pbwBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ))
    [LinearOrder (PbwGenIndex (PosRoot A) ι)]
    {wPos wNeg : PosRoot A → List ι}
    (hwPos : ∀ α, IsRootWord A α.1 (wPos α))
    (hwNeg : ∀ α, IsRootWord A α.1 (wNeg α))
    {Lpos Lneg : PosRoot A → ℕ → List (ι × ℕ)}
    (hLpos : ∀ α r, (Lpos α r).map Prod.fst = wPos α ∧ ((Lpos α r).map Prod.snd).sum = r)
    (hLneg : ∀ α r, (Lneg α r).map Prod.fst = wNeg α ∧ ((Lneg α r).map Prod.snd).sum = r) :
    ⇑(pbwBasis hA hd hsym hwPos hwNeg hLpos hLneg) = pbwMonomial A d Lpos Lneg := by
  dsimp only [pbwBasis]
  exact Module.Basis.coe_mk _ _

/-- Pointwise evaluation of `pbwBasis` at an exponent tuple `m`. -/
@[megatheorem_corollary]
theorem pbwBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ))
    [LinearOrder (PbwGenIndex (PosRoot A) ι)]
    {wPos wNeg : PosRoot A → List ι}
    (hwPos : ∀ α, IsRootWord A α.1 (wPos α))
    (hwNeg : ∀ α, IsRootWord A α.1 (wNeg α))
    {Lpos Lneg : PosRoot A → ℕ → List (ι × ℕ)}
    (hLpos : ∀ α r, (Lpos α r).map Prod.fst = wPos α ∧ ((Lpos α r).map Prod.snd).sum = r)
    (hLneg : ∀ α r, (Lneg α r).map Prod.fst = wNeg α ∧ ((Lneg α r).map Prod.snd).sum = r)
    (m : PbwGenIndex (PosRoot A) ι →₀ ℕ) :
    pbwBasis hA hd hsym hwPos hwNeg hLpos hLneg m = pbwMonomial A d Lpos Lneg m :=
  congr_fun (coe_pbwBasis hA hd hsym hwPos hwNeg hLpos hLneg) m

/-! ### Helpers for Rank-One Embedding and Verma Evaluation (under standard Lean axioms)-/

section Helpers

private def headDegPartition {ι : Type*} (w : List ι) (r : ℕ) : List (ι × ℕ) :=
  match w with
  | [] => []
  | j :: rest => (j, r) :: rest.map (fun k ↦ (k, 0))

private theorem sum_snd_map_zero {ι : Type*} (l : List ι) :
    ((l.map fun k ↦ (k, (0 : ℕ))).map Prod.snd).sum = 0 := by
  simp [Function.comp_def]

private theorem headDegPartition_spec {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℤ}
    {α : PosRoot A} {w : List ι} (hw : IsRootWord A α.1 w) (r : ℕ) :
    (headDegPartition w r).map Prod.fst = w ∧ ((headDegPartition w r).map Prod.snd).sum = r := by
  cases w with
  | nil =>
    exact ((isPosRoot_iff.mp α.2).1
      ((isRootWord_iff.mp hw).1.symm.trans (listWeight_nil (ι := ι)))).elim
  | cons j rest =>
    have hfst : (rest.map fun k : ι ↦ (k, (0 : ℕ))).map Prod.fst = rest := by
      rw [List.map_map]; exact List.map_id _
    have hsnd := sum_snd_map_zero rest
    refine ⟨by simp [headDegPartition, hfst], ?_⟩
    dsimp only [headDegPartition]
    rw [List.map_cons, List.sum_cons, hsnd, add_zero]

private theorem sort_mapDomain_of_strictMono {G : Type*} [LinearOrder G] {g : ℕ → G}
    (hg : StrictMono g) (m : ℕ →₀ ℕ) :
    (m.mapDomain g).support.sort (· ≤ ·) = (m.support.sort (· ≤ ·)).map g := by
  have hsupp : (m.mapDomain g).support = m.support.image g :=
    Finsupp.mapDomain_support_of_injective hg.injective m
  rw [hsupp]
  have hnodup : ((m.support.sort (· ≤ ·)).map g).Nodup :=
    (Finset.sort_nodup m.support (· ≤ ·)).map hg.injective
  have hpair : ((m.support.sort (· ≤ ·)).map g).Pairwise (· ≤ ·) :=
    (Finset.pairwise_sort m.support (· ≤ ·)).map g fun _ _ h ↦ hg.monotone h
  have hfin : ((m.support.sort (· ≤ ·)).map g).toFinset = m.support.image g := by
    ext x
    simp [Finset.mem_sort]
  rw [← hfin]
  exact (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair

private theorem pbwMonomial_mapDomain_eq {R ι : Type*} [LinearOrder (PbwGenIndex R ι)]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    {g : ℕ → PbwGenIndex R ι} (hg : StrictMono g) (m : ℕ →₀ ℕ) :
    pbwMonomial A d Lpos Lneg (m.mapDomain g) =
      ((m.support.sort (· ≤ ·)).map fun r ↦ pbwGen A d Lpos Lneg (g r) ^ m r).prod := by
  rw [pbwMonomial_def, sort_mapDomain_of_strictMono hg, List.map_map]
  refine congr_arg List.prod (List.map_congr_left fun r _ ↦ ?_)
  simp [Function.comp_apply, Finsupp.mapDomain_apply_of_injective hg.injective]

private theorem list_prod_smul_pow {B : Type*} [Ring B] [Algebra ℂ B]
    (c : ℕ → ℂ) (z : ℕ → B) (e : ℕ → ℕ) :
    ∀ l : List ℕ,
      (l.map fun r ↦ (c r • z r) ^ e r).prod =
        (l.map fun r ↦ c r ^ e r).prod • (l.map fun r ↦ z r ^ e r).prod
  | [] => by simp
  | r :: rest => by
    rw [List.map_cons, List.prod_cons, list_prod_smul_pow c z e rest,
      List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      smul_pow, smul_mul_smul_comm]

private def sl2TripleMonomial : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) × (ℕ →₀ ℕ) → YangianSl2
  | ⟨mF, mH, mE⟩ =>
      ((mF.support.sort (· ≤ ·)).map fun r ↦ sl2F r ^ mF r).prod *
      ((mH.support.sort (· ≤ ·)).map fun r ↦ sl2H r ^ mH r).prod *
      ((mE.support.sort (· ≤ ·)).map fun r ↦ sl2E r ^ mE r).prod

private noncomputable def sl2EmbedIdx {R ι : Type*} (α : R) (i : ι) :
    (ℕ →₀ ℕ) × (ℕ →₀ ℕ) × (ℕ →₀ ℕ) → (PbwGenIndex R ι →₀ ℕ)
  | ⟨mF, mH, mE⟩ =>
      mF.mapDomain (.xNeg α) + mH.mapDomain (.hGen i) + mE.mapDomain (.xPos α)

private theorem sl2EmbedIdx_injective {R ι : Type*} (α : R) (i : ι) :
    Function.Injective (sl2EmbedIdx α i) := by
  rintro ⟨f₁, h₁, e₁⟩ ⟨f₂, h₂, e₂⟩ heq
  have hinjF : Function.Injective (PbwGenIndex.xNeg α : ℕ → PbwGenIndex R ι) :=
    fun _ _ h ↦ (PbwGenIndex.xNeg.inj h).2
  have hinjH : Function.Injective (PbwGenIndex.hGen i : ℕ → PbwGenIndex R ι) :=
    fun _ _ h ↦ (PbwGenIndex.hGen.inj h).2
  have hinjE : Function.Injective (PbwGenIndex.xPos α : ℕ → PbwGenIndex R ι) :=
    fun _ _ h ↦ (PbwGenIndex.xPos.inj h).2
  have hnot_hF : ∀ (m : ℕ →₀ ℕ) (r : ℕ),
      (m.mapDomain (PbwGenIndex.hGen i : ℕ → PbwGenIndex R ι)) (.xNeg α r) = 0 := fun m r ↦
    Finsupp.mapDomain_of_notMem_range m _ (by rintro ⟨s, hs⟩; cases hs)
  have hnot_eF : ∀ (m : ℕ →₀ ℕ) (r : ℕ),
      (m.mapDomain (PbwGenIndex.xPos α : ℕ → PbwGenIndex R ι)) (.xNeg α r) = 0 := fun m r ↦
    Finsupp.mapDomain_of_notMem_range m _ (by rintro ⟨s, hs⟩; cases hs)
  have hnot_fH : ∀ (m : ℕ →₀ ℕ) (r : ℕ),
      (m.mapDomain (PbwGenIndex.xNeg α : ℕ → PbwGenIndex R ι)) (.hGen i r) = 0 := fun m r ↦
    Finsupp.mapDomain_of_notMem_range m _ (by rintro ⟨s, hs⟩; cases hs)
  have hnot_eH : ∀ (m : ℕ →₀ ℕ) (r : ℕ),
      (m.mapDomain (PbwGenIndex.xPos α : ℕ → PbwGenIndex R ι)) (.hGen i r) = 0 := fun m r ↦
    Finsupp.mapDomain_of_notMem_range m _ (by rintro ⟨s, hs⟩; cases hs)
  have hnot_fE : ∀ (m : ℕ →₀ ℕ) (r : ℕ),
      (m.mapDomain (PbwGenIndex.xNeg α : ℕ → PbwGenIndex R ι)) (.xPos α r) = 0 := fun m r ↦
    Finsupp.mapDomain_of_notMem_range m _ (by rintro ⟨s, hs⟩; cases hs)
  have hnot_hE : ∀ (m : ℕ →₀ ℕ) (r : ℕ),
      (m.mapDomain (PbwGenIndex.hGen i : ℕ → PbwGenIndex R ι)) (.xPos α r) = 0 := fun m r ↦
    Finsupp.mapDomain_of_notMem_range m _ (by rintro ⟨s, hs⟩; cases hs)
  have hf : f₁ = f₂ := Finsupp.ext fun r ↦ by
    have hr := DFunLike.congr_fun heq (.xNeg α r)
    simpa [sl2EmbedIdx, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinjF,
      hnot_hF, hnot_eF] using hr
  have hh : h₁ = h₂ := Finsupp.ext fun r ↦ by
    have hr := DFunLike.congr_fun heq (.hGen i r)
    simpa [sl2EmbedIdx, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinjH,
      hnot_fH, hnot_eH] using hr
  have he : e₁ = e₂ := Finsupp.ext fun r ↦ by
    have hr := DFunLike.congr_fun heq (.xPos α r)
    simpa [sl2EmbedIdx, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hinjE,
      hnot_fE, hnot_hE] using hr
  rw [hf, hh, he]

private def isNegIdx {R ι : Type*} : PbwGenIndex R ι → Prop
  | .xNeg _ _ => True
  | _ => False

private def isZeroIdx {R ι : Type*} : PbwGenIndex R ι → Prop
  | .hGen _ _ => True
  | _ => False

private def isPosIdx {R ι : Type*} : PbwGenIndex R ι → Prop
  | .xPos _ _ => True
  | _ => False

private instance instDecidablePredIsNegIdx {R ι : Type*} : DecidablePred (@isNegIdx R ι) :=
  fun g ↦ by cases g <;> dsimp [isNegIdx] <;> infer_instance

private instance instDecidablePredIsZeroIdx {R ι : Type*} : DecidablePred (@isZeroIdx R ι) :=
  fun g ↦ by cases g <;> dsimp [isZeroIdx] <;> infer_instance

private instance instDecidablePredIsPosIdx {R ι : Type*} : DecidablePred (@isPosIdx R ι) :=
  fun g ↦ by cases g <;> dsimp [isPosIdx] <;> infer_instance

private theorem of_mem_support_filter {α : Type*} {p : α → Prop} [DecidablePred p]
    {m : α →₀ ℕ} {g : α} (hg : g ∈ (m.filter p).support) : p g := by
  have hne := Finsupp.mem_support_iff.mp hg
  rw [Finsupp.filter_apply] at hne
  by_contra hp
  simp [hp] at hne

private theorem finsupp_split_pbwGenIndex {R ι : Type*} (m : PbwGenIndex R ι →₀ ℕ) :
    m = m.filter isNegIdx + m.filter isZeroIdx + m.filter isPosIdx := by
  ext g
  cases g <;> simp [isNegIdx, isZeroIdx, isPosIdx, Finsupp.filter_apply]

private theorem pbwMonomial_split_stdLinearOrder {R ι : Type*} [LinearOrder R] [LinearOrder ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    (m : PbwGenIndex R ι →₀ ℕ) :
    let _ := PbwGenIndex.stdLinearOrder R ι
    pbwMonomial A d Lpos Lneg m =
      pbwMonomial A d Lpos Lneg (m.filter isNegIdx) *
        pbwMonomial A d Lpos Lneg (m.filter isZeroIdx) *
        pbwMonomial A d Lpos Lneg (m.filter isPosIdx) := by
  dsimp only
  let _ := PbwGenIndex.stdLinearOrder R ι
  have h1 : pbwMonomial A d Lpos Lneg (m.filter isNegIdx + m.filter isZeroIdx) =
      pbwMonomial A d Lpos Lneg (m.filter isNegIdx) *
        pbwMonomial A d Lpos Lneg (m.filter isZeroIdx) := by
    refine pbwMonomial_add_of_lt A d Lpos Lneg fun g₁ hg₁ g₂ hg₂ ↦ ?_
    have h1' := of_mem_support_filter hg₁
    have h2' := of_mem_support_filter hg₂
    cases g₁ <;> try exact h1'.elim
    cases g₂ <;> try exact h2'.elim
    exact PbwGenIndex.stdLinearOrder_xNeg_lt_hGen _ _ _ _
  have h2 : pbwMonomial A d Lpos Lneg
      ((m.filter isNegIdx + m.filter isZeroIdx) + m.filter isPosIdx) =
      pbwMonomial A d Lpos Lneg (m.filter isNegIdx + m.filter isZeroIdx) *
        pbwMonomial A d Lpos Lneg (m.filter isPosIdx) := by
    refine pbwMonomial_add_of_lt A d Lpos Lneg fun g₁ hg₁ g₂ hg₂ ↦ ?_
    have h2' := of_mem_support_filter hg₂
    cases g₂ <;> try exact h2'.elim
    rcases Finset.mem_union.mp (Finsupp.support_add hg₁) with hn | hz
    · have hn' := of_mem_support_filter hn
      cases g₁ <;> try exact hn'.elim
      exact PbwGenIndex.stdLinearOrder_xNeg_lt_xPos _ _ _ _
    · have hz' := of_mem_support_filter hz
      cases g₁ <;> try exact hz'.elim
      exact PbwGenIndex.stdLinearOrder_hGen_lt_xPos _ _ _ _
  conv_lhs => rw [finsupp_split_pbwGenIndex m]
  rw [h2, h1]

private theorem pbwMonomial_mul_hGen_of_filter_pos_eq_zero {R ι : Type*}
    [LinearOrder R] [LinearOrder ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ) (Lpos Lneg : R → ℕ → List (ι × ℕ))
    {m : PbwGenIndex R ι →₀ ℕ} (hm_pos : m.filter isPosIdx = 0) (i : ι) (r : ℕ) :
    let _ := PbwGenIndex.stdLinearOrder R ι
    pbwMonomial A d Lpos Lneg m * hGen A d i r =
      pbwMonomial A d Lpos Lneg (m + Finsupp.single (.hGen i r) 1) := by
  dsimp only
  let _ := PbwGenIndex.stdLinearOrder R ι
  have hsplit := pbwMonomial_split_stdLinearOrder A d Lpos Lneg m
  dsimp only at hsplit
  rw [hm_pos, pbwMonomial_zero, mul_one] at hsplit
  have hm_eq : m = m.filter isNegIdx + m.filter isZeroIdx := by
    have hs := finsupp_split_pbwGenIndex m; rwa [hm_pos, add_zero] at hs
  have hzero_supp : ∀ g ∈ (m.filter isZeroIdx).support, ∃ j s, g = .hGen j s := fun g hg ↦ by
    have hg' := of_mem_support_filter hg
    cases g <;> try exact hg'.elim
    exact ⟨_, _, rfl⟩
  rw [hsplit, mul_assoc, pbwMonomial_mul_hGen_of_support_hGen A d Lpos Lneg hzero_supp i r]
  have hadd : pbwMonomial A d Lpos Lneg
      (m.filter isNegIdx + (m.filter isZeroIdx + Finsupp.single (.hGen i r) 1)) =
      pbwMonomial A d Lpos Lneg (m.filter isNegIdx) *
        pbwMonomial A d Lpos Lneg (m.filter isZeroIdx + Finsupp.single (.hGen i r) 1) := by
    refine pbwMonomial_add_of_lt A d Lpos Lneg fun g₁ hg₁ g₂ hg₂ ↦ ?_
    have h1' := of_mem_support_filter hg₁
    cases g₁ <;> try exact h1'.elim
    rcases Finset.mem_union.mp (Finsupp.support_add hg₂) with hz | hs
    · obtain ⟨j, s, rfl⟩ := hzero_supp g₂ hz
      exact PbwGenIndex.stdLinearOrder_xNeg_lt_hGen _ _ _ _
    · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
      exact PbwGenIndex.stdLinearOrder_xNeg_lt_hGen _ _ _ _
  rw [← hadd, ← add_assoc, ← hm_eq]

private theorem counit_pbwMonomial_eq_zero_of_isPosIdx {R ι : Type*}
    [LinearOrder (PbwGenIndex R ι)] (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (Lpos Lneg : R → ℕ → List (ι × ℕ)) {m : PbwGenIndex R ι →₀ ℕ}
    (hm_ne : m ≠ 0) (hm_pos : ∀ g ∈ m.support, ∃ α r, g = .xPos α r) :
    counit A d (pbwMonomial A d Lpos Lneg m) = 0 := by
  obtain ⟨g₀, hg₀⟩ := Finsupp.support_nonempty_iff.mpr hm_ne
  obtain ⟨α, r, rfl⟩ := hm_pos g₀ hg₀
  rw [pbwMonomial_def, map_list_prod]
  refine List.prod_eq_zero (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨.xPos α r,
    (Finset.mem_sort _).mpr hg₀, rfl⟩, ?_⟩)
  rw [pbwGen_xPos, map_pow, counit_rootBracketPos,
    zero_pow (Finsupp.mem_support_iff.mp hg₀)]

private def vermaEvalFactor {R ι : Type*} (μ : ι → ℕ → ℂ) : PbwGenIndex R ι → ℕ → ℂ
  | .hGen i r, k => μ i r ^ k
  | _, _ => 1

private noncomputable def vermaEvalCoeff {R ι : Type*} [DecidableEq R] [DecidableEq ι]
    (μ : ι → ℕ → ℂ) (m : PbwGenIndex R ι →₀ ℕ) : ℂ :=
  if m.filter isNegIdx = 0 ∧ m.filter isPosIdx = 0 then m.prod (vermaEvalFactor μ) else 0

private theorem vermaEvalCoeff_zero {R ι : Type*} [DecidableEq R] [DecidableEq ι]
    (μ : ι → ℕ → ℂ) :
    vermaEvalCoeff μ (0 : PbwGenIndex R ι →₀ ℕ) = 1 := by
  have hneg : (0 : PbwGenIndex R ι →₀ ℕ).filter isNegIdx = 0 := by ext; simp [Finsupp.filter_apply]
  have hpos : (0 : PbwGenIndex R ι →₀ ℕ).filter isPosIdx = 0 := by ext; simp [Finsupp.filter_apply]
  simp [vermaEvalCoeff, hneg, hpos]

private theorem vermaEvalCoeff_add_single_hGen {R ι : Type*} [DecidableEq R] [DecidableEq ι]
    (μ : ι → ℕ → ℂ) {m : PbwGenIndex R ι →₀ ℕ} (hm_pos : m.filter isPosIdx = 0)
    (i : ι) (r : ℕ) :
    vermaEvalCoeff μ (m + Finsupp.single (.hGen i r) 1) =
      μ i r * vermaEvalCoeff μ m := by
  let s : PbwGenIndex R ι →₀ ℕ := Finsupp.single (.hGen i r) 1
  change vermaEvalCoeff μ (m + s) = μ i r * vermaEvalCoeff μ m
  have hs_neg : s.filter isNegIdx = 0 := by
    ext g; rw [Finsupp.filter_apply]
    by_cases hg : g = .hGen i r
    · subst hg; simp [isNegIdx]
    · simp [s, hg]
  have hs_pos : s.filter isPosIdx = 0 := by
    ext g; rw [Finsupp.filter_apply]
    by_cases hg : g = .hGen i r
    · subst hg; simp [isPosIdx]
    · simp [s, hg]
  have hfilt_neg : (m + s).filter isNegIdx = m.filter isNegIdx := by
    rw [Finsupp.filter_add, hs_neg, add_zero]
  have hfilt_pos : (m + s).filter isPosIdx = 0 := by
    rw [Finsupp.filter_add, hm_pos, hs_pos, add_zero]
  by_cases hm_neg : m.filter isNegIdx = 0
  · simp only [vermaEvalCoeff, hfilt_neg, hfilt_pos, hm_neg, hm_pos, and_self, ↓reduceIte]
    rw [Finsupp.prod_add_index' (fun g ↦ by cases g <;> simp [vermaEvalFactor])
      (fun g k₁ k₂ ↦ by cases g <;> simp [vermaEvalFactor, pow_add])]
    have hs_prod : s.prod (vermaEvalFactor μ) = μ i r := by
      dsimp only [s]
      rw [Finsupp.prod_single_index (by simp [vermaEvalFactor])]
      simp [vermaEvalFactor]
    rw [hs_prod, mul_comm]
  · simp [vermaEvalCoeff, hfilt_neg, hm_neg]

private theorem pbwMonomial_mul_posIdx_vermaEval_zero {R ι : Type*} [DecidableEq R]
    [DecidableEq ι] [LinearOrder R] [LinearOrder ι]
    (A : Matrix ι ι ℤ) (d : ι → ℂ)
    (Lpos Lneg : R → ℕ → List (ι × ℕ)) (μ : ι → ℕ → ℂ)
    {φ : Yangian A d →ₗ[ℂ] ℂ}
    (hφ_mon : ∀ m : PbwGenIndex R ι →₀ ℕ,
      φ (@pbwMonomial R ι (PbwGenIndex.stdLinearOrder R ι) A d Lpos Lneg m) =
        vermaEvalCoeff μ m)
    (m m' : PbwGenIndex R ι →₀ ℕ) (hm'_ne : m' ≠ 0)
    (hm'_pos : ∀ g ∈ m'.support, ∃ α s, g = .xPos α s) :
    let _ : LinearOrder (PbwGenIndex R ι) := PbwGenIndex.stdLinearOrder R ι
    φ (pbwMonomial A d Lpos Lneg (m.filter isNegIdx) *
        pbwMonomial A d Lpos Lneg (m.filter isZeroIdx) *
        pbwMonomial A d Lpos Lneg m') = 0 := by
  dsimp only
  let instOrd : LinearOrder (PbwGenIndex R ι) := PbwGenIndex.stdLinearOrder R ι
  let mTot := m.filter isNegIdx + m.filter isZeroIdx + m'
  have htot_neg : mTot.filter isNegIdx = m.filter isNegIdx := by
    dsimp only [mTot]; rw [Finsupp.filter_add, Finsupp.filter_add]
    have h1 : (m.filter isNegIdx).filter isNegIdx = m.filter isNegIdx := by
      ext g; by_cases hp : isNegIdx g <;> simp [hp]
    have h2 : (m.filter isZeroIdx).filter isNegIdx = 0 := by
      ext g; cases g <;> simp [isZeroIdx, isNegIdx, Finsupp.filter_apply]
    have h3 : m'.filter isNegIdx = 0 := by
      ext g; by_cases hg : g ∈ m'.support
      · obtain ⟨_, _, rfl⟩ := hm'_pos g hg; simp [isNegIdx, Finsupp.filter_apply]
      · simp [Finsupp.filter_apply, Finsupp.notMem_support_iff.mp hg]
    rw [h1, h2, h3, add_zero, add_zero]
  have htot_zero : mTot.filter isZeroIdx = m.filter isZeroIdx := by
    dsimp only [mTot]; rw [Finsupp.filter_add, Finsupp.filter_add]
    have h1 : (m.filter isNegIdx).filter isZeroIdx = 0 := by
      ext g; cases g <;> simp [isNegIdx, isZeroIdx, Finsupp.filter_apply]
    have h2 : (m.filter isZeroIdx).filter isZeroIdx = m.filter isZeroIdx := by
      ext g; by_cases hp : isZeroIdx g <;> simp [hp]
    have h3 : m'.filter isZeroIdx = 0 := by
      ext g; by_cases hg : g ∈ m'.support
      · obtain ⟨_, _, rfl⟩ := hm'_pos g hg; simp [isZeroIdx, Finsupp.filter_apply]
      · simp [Finsupp.filter_apply, Finsupp.notMem_support_iff.mp hg]
    rw [h1, h2, h3, zero_add, add_zero]
  have htot_pos : mTot.filter isPosIdx = m' := by
    dsimp only [mTot]; rw [Finsupp.filter_add, Finsupp.filter_add]
    have h1 : (m.filter isNegIdx).filter isPosIdx = 0 := by
      ext g; cases g <;> simp [isNegIdx, isPosIdx, Finsupp.filter_apply]
    have h2 : (m.filter isZeroIdx).filter isPosIdx = 0 := by
      ext g; cases g <;> simp [isZeroIdx, isPosIdx, Finsupp.filter_apply]
    have h3 : m'.filter isPosIdx = m' := by
      ext g; by_cases hg : g ∈ m'.support
      · obtain ⟨_, _, rfl⟩ := hm'_pos g hg; simp [isPosIdx, Finsupp.filter_apply]
      · simp [Finsupp.filter_apply, Finsupp.notMem_support_iff.mp hg]
    rw [h1, h2, h3, zero_add, zero_add]
  have hsplit := pbwMonomial_split_stdLinearOrder A d Lpos Lneg mTot
  dsimp only at hsplit
  rw [htot_neg, htot_zero, htot_pos] at hsplit
  rw [← hsplit, hφ_mon mTot]
  simp only [vermaEvalCoeff, htot_pos, hm'_ne, and_false, ↓reduceIte]

end Helpers

/-! ### Rank-One Subalgebra Isomorphism $Y(\mathfrak{sl}_2) \simeq Y_i$ -/

/-- Injectivity of the canonical rank-one homomorphism `embedSl2` into `Yangian A d` for any
finite-type Cartan matrix `A` with nonzero symmetrizing scalars `d`. -/
@[megatheorem_corollary]
theorem embedSl2_injective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) :
    Function.Injective (embedSl2 A d i (hA.diag i) (hd i)) := by
  classical
  let instFinR : Fintype (PosRoot A) := @Fintype.ofFinite (PosRoot A) (finite_posRoot hA)
  let eR := Fintype.equivFin (PosRoot A)
  let eI := Fintype.equivFin ι
  let ordR : LinearOrder (PosRoot A) := LinearOrder.lift' eR eR.injective
  let ordI : LinearOrder ι := LinearOrder.lift' eI eI.injective
  let instOrdG : LinearOrder (PbwGenIndex (PosRoot A) ι) :=
    @PbwGenIndex.stdLinearOrder (PosRoot A) ι ordR ordI
  let αᵢ : PosRoot A := PosRoot.simple hA i
  let w : PosRoot A → List ι := fun α ↦
    if α = αᵢ then [i] else Classical.choose (PosRoot.exists_isRootWord hA α)
  have hw : ∀ α, IsRootWord A α.1 (w α) := fun α ↦ by
    dsimp only [w]
    split_ifs with h
    · subst h; dsimp only [αᵢ]; rw [PosRoot.coe_simple]; exact isRootWord_singleton hA i
    · exact Classical.choose_spec (PosRoot.exists_isRootWord hA α)
  let L : PosRoot A → ℕ → List (ι × ℕ) := fun α r ↦ headDegPartition (w α) r
  have hL : ∀ α r, (L α r).map Prod.fst = w α ∧ ((L α r).map Prod.snd).sum = r :=
    fun α r ↦ headDegPartition_spec (hw α) r
  have hli := (levendorskii_pbw hA hd hsym hw hw hL hL).1
  have hli_comp := hli.comp (sl2EmbedIdx αᵢ i) (sl2EmbedIdx_injective αᵢ i)
  have hmonoF : StrictMono (PbwGenIndex.xNeg αᵢ : ℕ → PbwGenIndex (PosRoot A) ι) :=
    fun _ _ hrs ↦ @PbwGenIndex.stdLinearOrder_xNeg_lt_xNeg _ _ ordR ordI αᵢ _ _ hrs
  have hmonoH : StrictMono (PbwGenIndex.hGen i : ℕ → PbwGenIndex (PosRoot A) ι) :=
    fun _ _ hrs ↦ @PbwGenIndex.stdLinearOrder_hGen_lt_hGen _ _ ordR ordI i _ _ hrs
  have hmonoE : StrictMono (PbwGenIndex.xPos αᵢ : ℕ → PbwGenIndex (PosRoot A) ι) :=
    fun _ _ hrs ↦ @PbwGenIndex.stdLinearOrder_xPos_lt_xPos _ _ ordR ordI αᵢ _ _ hrs
  let φ := embedSl2 A d i (hA.diag i) (hd i)
  let sdi := Complex.sqrt (d i)
  have hsdi : sdi ≠ 0 := complex_sqrt_ne_zero (hd i)
  let cFE : ℕ → ℂ := fun r ↦ (d i)⁻¹ ^ r * sdi⁻¹
  let cH : ℕ → ℂ := fun r ↦ (d i)⁻¹ ^ (r + 1)
  have hcFE_ne : ∀ r, cFE r ≠ 0 := fun r ↦
    mul_ne_zero (pow_ne_zero r (inv_ne_zero (hd i))) (inv_ne_zero hsdi)
  have hcH_ne : ∀ r, cH r ≠ 0 := fun r ↦ pow_ne_zero (r + 1) (inv_ne_zero (hd i))
  have himg : ∀ t : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) × (ℕ →₀ ℕ),
      ∃ c : ℂ, c ≠ 0 ∧ φ (sl2TripleMonomial t) =
        c • pbwMonomial A d L L (sl2EmbedIdx αᵢ i t) := by
    rintro ⟨mF, mH, mE⟩
    let sF := (mF.support.sort (· ≤ ·)).map fun r ↦ cFE r ^ mF r
    let sH := (mH.support.sort (· ≤ ·)).map fun r ↦ cH r ^ mH r
    let sE := (mE.support.sort (· ≤ ·)).map fun r ↦ cFE r ^ mE r
    have hsF_ne : sF.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ by
      obtain ⟨r, _, hr⟩ := List.mem_map.mp h0; exact pow_ne_zero _ (hcFE_ne r) hr
    have hsH_ne : sH.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ by
      obtain ⟨r, _, hr⟩ := List.mem_map.mp h0; exact pow_ne_zero _ (hcH_ne r) hr
    have hsE_ne : sE.prod ≠ 0 := List.prod_ne_zero fun h0 ↦ by
      obtain ⟨r, _, hr⟩ := List.mem_map.mp h0; exact pow_ne_zero _ (hcFE_ne r) hr
    refine ⟨sF.prod * sH.prod * sE.prod, mul_ne_zero (mul_ne_zero hsF_ne hsH_ne) hsE_ne, ?_⟩
    have hL_pos : ∀ r, pbwGen A d L L (.xPos αᵢ r) = xPos A d i r := fun r ↦ by
      simp [pbwGen_xPos, L, headDegPartition, w]
    have hL_neg : ∀ r, pbwGen A d L L (.xNeg αᵢ r) = xNeg A d i r := fun r ↦ by
      simp [pbwGen_xNeg, L, headDegPartition, w]
    have hpbw_add1 : pbwMonomial A d L L (mF.mapDomain (.xNeg αᵢ) + mH.mapDomain (.hGen i)) =
        pbwMonomial A d L L (mF.mapDomain (.xNeg αᵢ)) *
          pbwMonomial A d L L (mH.mapDomain (.hGen i)) := by
      refine pbwMonomial_add_of_lt A d L L fun g₁ hg₁ g₂ hg₂ ↦ ?_
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg₁)
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg₂)
      exact @PbwGenIndex.stdLinearOrder_xNeg_lt_hGen _ _ ordR ordI αᵢ r₁ i r₂
    have hpbw_add2 : pbwMonomial A d L L (sl2EmbedIdx αᵢ i ⟨mF, mH, mE⟩) =
        pbwMonomial A d L L (mF.mapDomain (.xNeg αᵢ) + mH.mapDomain (.hGen i)) *
          pbwMonomial A d L L (mE.mapDomain (.xPos αᵢ)) := by
      refine pbwMonomial_add_of_lt A d L L fun g₁ hg₁ g₂ hg₂ ↦ ?_
      obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hg₂)
      rcases Finset.mem_union.mp (Finsupp.support_add hg₁) with hf | hh
      · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hf)
        exact @PbwGenIndex.stdLinearOrder_xNeg_lt_xPos _ _ ordR ordI αᵢ r₁ αᵢ r₂
      · obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hh)
        exact @PbwGenIndex.stdLinearOrder_hGen_lt_xPos _ _ ordR ordI i r₁ αᵢ r₂
    rw [hpbw_add2, hpbw_add1,
      pbwMonomial_mapDomain_eq A d L L hmonoF,
      pbwMonomial_mapDomain_eq A d L L hmonoH,
      pbwMonomial_mapDomain_eq A d L L hmonoE]
    simp only [hL_neg, hL_pos, pbwGen_hGen]
    dsimp only [sl2TripleMonomial]
    rw [map_mul, map_mul, map_list_prod, map_list_prod, map_list_prod,
      List.map_map, List.map_map, List.map_map]
    have hmapF : ((mF.support.sort (· ≤ ·)).map (φ ∘ fun r ↦ sl2F r ^ mF r)) =
        (mF.support.sort (· ≤ ·)).map fun r ↦ (cFE r • xNeg A d i r) ^ mF r :=
      List.map_congr_left fun r _ ↦ by simp [Function.comp_apply, φ, cFE, sdi]
    have hmapH : ((mH.support.sort (· ≤ ·)).map (φ ∘ fun r ↦ sl2H r ^ mH r)) =
        (mH.support.sort (· ≤ ·)).map fun r ↦ (cH r • hGen A d i r) ^ mH r :=
      List.map_congr_left fun r _ ↦ by simp [Function.comp_apply, φ, cH]
    have hmapE : ((mE.support.sort (· ≤ ·)).map (φ ∘ fun r ↦ sl2E r ^ mE r)) =
        (mE.support.sort (· ≤ ·)).map fun r ↦ (cFE r • xPos A d i r) ^ mE r :=
      List.map_congr_left fun r _ ↦ by simp [Function.comp_apply, φ, cFE, sdi]
    rw [hmapF, hmapH, hmapE,
      list_prod_smul_pow cFE (xNeg A d i) mF,
      list_prod_smul_pow cH (hGen A d i) mH,
      list_prod_smul_pow cFE (xPos A d i) mE,
      smul_mul_smul_comm, smul_mul_smul_comm]
  choose c hc_ne hc_eq using himg
  rw [injective_iff_map_eq_zero]
  intro x hx0
  have hspan_top : x ∈ Submodule.span ℂ (Set.range sl2TripleMonomial) := by
    have hset : Set.range sl2TripleMonomial =
        {y : YangianSl2 | ∃ (mF mH mE : ℕ →₀ ℕ),
          y = ((mF.support.sort (· ≤ ·)).map fun r ↦ sl2F r ^ mF r).prod *
              ((mH.support.sort (· ≤ ·)).map fun r ↦ sl2H r ^ mH r).prod *
              ((mE.support.sort (· ≤ ·)).map fun r ↦ sl2E r ^ mE r).prod} := by
      ext y; constructor
      · rintro ⟨⟨mF, mH, mE⟩, rfl⟩; exact ⟨mF, mH, mE, rfl⟩
      · rintro ⟨mF, mH, mE, rfl⟩; exact ⟨⟨mF, mH, mE⟩, rfl⟩
    rw [hset, sl2OrderedPbwSpan_eq_top]
    exact Submodule.mem_top
  obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan_top
  have hsum0 : ∑ t ∈ f.support, (f t * c t) •
      (pbwMonomial A d L L ∘ sl2EmbedIdx αᵢ i) t = 0 := by
    have hφ : φ (f.sum fun t a ↦ a • sl2TripleMonomial t) = 0 := hx0
    rw [Finsupp.sum, map_sum] at hφ
    rw [← hφ]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, hc_eq t, smul_smul, Function.comp_apply]
  have hf_zero : f = 0 := by
    ext t
    by_cases ht : t ∈ f.support
    · have hfc0 : f t * c t = 0 :=
        linearIndependent_iff'.mp hli_comp f.support (fun s ↦ f s * c s) hsum0 t ht
      exact (mul_eq_zero.mp hfc0).resolve_right (hc_ne t)
    · exact Finsupp.notMem_support_iff.mp ht
  simp [hf_zero]

/-- Canonical `ℂ`-algebra isomorphism $Y(\mathfrak{sl}_2) \simeq_{\mathbb{C}} Y_i$ between
`YangianSl2` and the rank-one vertex subalgebra `subalgebraYi A d i` of `Yangian A d`. -/
@[megatheorem_corollary]
noncomputable def embedSl2Equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) :
    YangianSl2 ≃ₐ[ℂ] subalgebraYi A d i :=
  (AlgEquiv.ofInjective (embedSl2 A d i (hA.diag i) (hd i))
    (embedSl2_injective hA hd hsym i)).trans
    (Subalgebra.equivOfEq _ _ (range_embedSl2_eq_subalgebraYi A d i (hA.diag i) (hd i)))

@[simp, megatheorem_corollary]
theorem coe_embedSl2Equiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (i : ι) (x : YangianSl2) :
    (embedSl2Equiv hA hd hsym i x : Yangian A d) =
      embedSl2 A d i (hA.diag i) (hd i) x := by
  rfl

/-! ### Verma Nonvanishing and Existence of Simple Highest-Weight Modules -/

section VermaNonvanishing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℂ}

/-- For any finite-type Cartan matrix `A` with nonzero symmetrizing scalars `d` and any weight
family `μ : ι → ℕ → ℂ`, the unit `1` does not belong to `vermaLeftIdeal A d μ`. -/
@[megatheorem_corollary]
theorem one_notMem_vermaLeftIdeal
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    (1 : Yangian A d) ∉ vermaLeftIdeal A d μ := by
  classical
  let instFinR : Fintype (PosRoot A) := @Fintype.ofFinite (PosRoot A) (finite_posRoot hA)
  let eR := Fintype.equivFin (PosRoot A)
  let eI := Fintype.equivFin ι
  let ordR : LinearOrder (PosRoot A) := LinearOrder.lift' eR eR.injective
  let ordI : LinearOrder ι := LinearOrder.lift' eI eI.injective
  let instOrdG : LinearOrder (PbwGenIndex (PosRoot A) ι) :=
    @PbwGenIndex.stdLinearOrder (PosRoot A) ι ordR ordI
  let G := PbwGenIndex (PosRoot A) ι
  let w : PosRoot A → List ι := fun α ↦ Classical.choose (PosRoot.exists_isRootWord hA α)
  have hw : ∀ α, IsRootWord A α.1 (w α) :=
    fun α ↦ Classical.choose_spec (PosRoot.exists_isRootWord hA α)
  let L : PosRoot A → ℕ → List (ι × ℕ) := fun α r ↦ headDegPartition (w α) r
  have hL : ∀ α r, (L α r).map Prod.fst = w α ∧ ((L α r).map Prod.snd).sum = r :=
    fun α r ↦ headDegPartition_spec (hw α) r
  have hlpbw := levendorskii_pbw hA hd hsym hw hw hL hL
  let B : Module.Basis (G →₀ ℕ) ℂ (Yangian A d) := pbwBasis hA hd hsym hw hw hL hL
  let φ : Yangian A d →ₗ[ℂ] ℂ := B.constr ℂ (vermaEvalCoeff μ)
  have hφ_mon : ∀ m : G →₀ ℕ, φ (pbwMonomial A d L L m) = vermaEvalCoeff μ m := fun m ↦ by
    have hBm : B m = pbwMonomial A d L L m :=
      congr_fun (coe_pbwBasis hA hd hsym hw hw hL hL) m
    rw [← hBm]
    exact B.constr_basis ℂ (vermaEvalCoeff μ) m
  let posAugSpan : Submodule ℂ (Yangian A d) :=
    Submodule.span ℂ {y | ∃ m' : G →₀ ℕ, m' ≠ 0 ∧
      (∀ g ∈ m'.support, ∃ α s, g = .xPos α s) ∧ y = pbwMonomial A d L L m'}
  have hsubPos_aug : ∀ c ∈ subPos A d, counit A d c = 0 → c ∈ posAugSpan := by
    intro c hc hε
    have hc_span : c ∈ (subPos A d).toSubmodule := hc
    rw [hlpbw.2.2.1] at hc_span
    have hdiff : c - algebraMap ℂ (Yangian A d) (counit A d c) ∈ posAugSpan := by
      refine Submodule.span_induction
        (p := fun y _ ↦ y - algebraMap ℂ (Yangian A d) (counit A d y) ∈ posAugSpan)
        ?_ (by simp)
        (fun x y _ _ hx hy ↦ by
          have heq : x + y - algebraMap ℂ (Yangian A d) (counit A d (x + y)) =
              (x - algebraMap ℂ (Yangian A d) (counit A d x)) +
                (y - algebraMap ℂ (Yangian A d) (counit A d y)) := by
            simp only [map_add]; abel
          rw [heq]; exact posAugSpan.add_mem hx hy)
        (fun α x _ hx ↦ by
          have heq : α • x - algebraMap ℂ (Yangian A d) (counit A d (α • x)) =
              α • (x - algebraMap ℂ (Yangian A d) (counit A d x)) := by
            rw [map_smul, smul_eq_mul, Algebra.algebraMap_eq_smul_one,
              Algebra.algebraMap_eq_smul_one]
            module
          rw [heq]; exact posAugSpan.smul_mem α hx) hc_span
      rintro _ ⟨m', hm'_pos, rfl⟩
      rcases eq_or_ne m' 0 with rfl | hm'_ne
      · simp
      · rw [counit_pbwMonomial_eq_zero_of_isPosIdx A d L L hm'_ne hm'_pos, map_zero, sub_zero]
        exact Submodule.subset_span ⟨m', hm'_ne, hm'_pos, rfl⟩
    simpa [hε] using hdiff
  have hkill_posAug : ∀ (m : G →₀ ℕ) {c : Yangian A d}, c ∈ posAugSpan →
      φ (pbwMonomial A d L L (m.filter isNegIdx) *
        pbwMonomial A d L L (m.filter isZeroIdx) * c) = 0 := by
    intro m c hc
    let a := pbwMonomial A d L L (m.filter isNegIdx)
    let b := pbwMonomial A d L L (m.filter isZeroIdx)
    refine Submodule.span_induction (p := fun y _ ↦ φ (a * b * y) = 0)
      (by rintro _ ⟨m', hm'_ne, hm'_pos, rfl⟩
          exact @pbwMonomial_mul_posIdx_vermaEval_zero (PosRoot A) ι _ _ ordR ordI
            A d L L μ φ hφ_mon m m' hm'_ne hm'_pos)
      (by simp)
      (fun x y _ _ hx hy ↦ by rw [mul_add, map_add, hx, hy, add_zero])
      (fun α x _ hx ↦ by rw [mul_smul_comm, map_smul, hx, smul_zero]) hc
  have hφ_xPos : ∀ (z : Yangian A d) (j : ι) (s : ℕ), φ (z * xPos A d j s) = 0 := by
    intro z j s
    have hz_top : z ∈ Submodule.span ℂ (Set.range (pbwMonomial A d L L)) := by
      rw [hlpbw.2.1]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun u _ ↦ φ (u * xPos A d j s) = 0)
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul, map_add, hu, hv, add_zero])
      (fun α u _ hu ↦ by rw [smul_mul_assoc, map_smul, hu, smul_zero]) hz_top
    rintro _ ⟨m, rfl⟩
    have hsplit := @pbwMonomial_split_stdLinearOrder (PosRoot A) ι ordR ordI A d L L m
    dsimp only at hsplit
    rw [hsplit, mul_assoc (_ * _)]
    have hc_sub : pbwMonomial A d L L (m.filter isPosIdx) * xPos A d j s ∈ subPos A d :=
      (subPos A d).mul_mem
        (pbwMonomial_mem_subPos A d L L fun g hg ↦ by
          have hg' := of_mem_support_filter hg
          cases g <;> try exact hg'.elim
          exact ⟨_, _, rfl⟩)
        (xPos_mem_subPos j s)
    have hc_eps : counit A d (pbwMonomial A d L L (m.filter isPosIdx) * xPos A d j s) = 0 := by
      rw [map_mul, counit_xPos, mul_zero]
    exact hkill_posAug m (hsubPos_aug _ hc_sub hc_eps)
  have hker_pos : ∀ u ∈ vermaPosLeftIdeal A d, ∀ z : Yangian A d, φ (z * u) = 0 := by
    intro u hu
    rw [vermaPosLeftIdeal_def] at hu
    refine Submodule.span_induction (p := fun v _ ↦ ∀ z : Yangian A d, φ (z * v) = 0)
      (by rintro _ ⟨j, s, rfl⟩ z; exact hφ_xPos z j s)
      (fun z ↦ by simp)
      (fun _ _ _ _ hx hy z ↦ by rw [mul_add, map_add, hx z, hy z, add_zero])
      (fun a _ _ hx z ↦ by change φ (z * (a * _)) = 0; rw [← mul_assoc]; exact hx (z * a)) hu
  have hφ_hGen : ∀ (z : Yangian A d) (i : ι) (r : ℕ),
      φ (z * (hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r))) = 0 := by
    intro z i r
    have hz_top : z ∈ Submodule.span ℂ (Set.range (pbwMonomial A d L L)) := by
      rw [hlpbw.2.1]; exact Submodule.mem_top
    refine Submodule.span_induction
      (p := fun u _ ↦ φ (u * (hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r))) = 0)
      ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_mul, map_add, hu, hv, add_zero])
      (fun α u _ hu ↦ by rw [smul_mul_assoc, map_smul, hu, smul_zero]) hz_top
    rintro _ ⟨m, rfl⟩
    by_cases hm_pos : m.filter isPosIdx = 0
    · have hmh := @pbwMonomial_mul_hGen_of_filter_pos_eq_zero (PosRoot A) ι ordR ordI
        A d L L m hm_pos i r
      dsimp only at hmh
      have hsc : pbwMonomial A d L L m * algebraMap ℂ (Yangian A d) (μ i r) =
          μ i r • pbwMonomial A d L L m := by
        rw [← Algebra.commutes, Algebra.smul_def]
      rw [mul_sub, hmh, hsc, map_sub, map_smul, hφ_mon, hφ_mon, smul_eq_mul,
        vermaEvalCoeff_add_single_hGen μ hm_pos i r, sub_self]
    · have hpos_supp : ∀ g ∈ (m.filter isPosIdx).support, ∃ α s, g = .xPos α s := fun g hg ↦ by
        have hg' := of_mem_support_filter hg
        cases g <;> try exact hg'.elim
        exact ⟨_, _, rfl⟩
      have hc_ideal : pbwMonomial A d L L (m.filter isPosIdx) ∈ vermaPosLeftIdeal A d :=
        subPos_mem_vermaPosLeftIdeal_of_counit_eq_zero A d
          (pbwMonomial_mem_subPos A d L L hpos_supp)
          (counit_pbwMonomial_eq_zero_of_isPosIdx A d L L hm_pos hpos_supp)
      have hb_zero : hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r) ∈ subZero A d :=
        (subZero A d).sub_mem (hGen_mem_subZero i r) ((subZero A d).algebraMap_mem _)
      have hcb_ideal := vermaPosLeftIdeal_mul_subZero A d hb_zero hc_ideal
      have hsplit := @pbwMonomial_split_stdLinearOrder (PosRoot A) ι ordR ordI A d L L m
      dsimp only at hsplit
      rw [hsplit, mul_assoc (_ * _)]
      exact hker_pos _ hcb_ideal _
  intro h1_mem
  rw [vermaLeftIdeal_def] at h1_mem
  have hker_all : ∀ u ∈ Submodule.span (Yangian A d)
      ({x | ∃ i r, x = xPos A d i r} ∪
        {x | ∃ i r, x = hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r)}),
      ∀ z : Yangian A d, φ (z * u) = 0 := fun u hu ↦
    Submodule.span_induction (p := fun v _ ↦ ∀ z : Yangian A d, φ (z * v) = 0)
      (by rintro _ (⟨j, s, rfl⟩ | ⟨i, r, rfl⟩) z
          · exact hφ_xPos z j s
          · exact hφ_hGen z i r)
      (fun z ↦ by simp)
      (fun _ _ _ _ hx hy z ↦ by rw [mul_add, map_add, hx z, hy z, add_zero])
      (fun a _ _ hx z ↦ by change φ (z * (a * _)) = 0; rw [← mul_assoc]; exact hx (z * a)) hu
  have hφ1_zero : φ 1 = 0 := by simpa using hker_all 1 h1_mem 1
  have hφ1_one : φ 1 = 1 := by
    rw [← pbwMonomial_zero A d L L, hφ_mon, vermaEvalCoeff_zero]
  exact one_ne_zero (hφ1_one.symm.trans hφ1_zero)

/-- Nonvanishing of the Verma generator `vermaGen A d μ` for any finite-type Cartan matrix `A` with
nonzero symmetrizing scalars `d` and any weight `μ : ι → ℕ → ℂ`
(via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem vermaGen_ne_zero
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    vermaGen A d μ ≠ 0 := by
  intro h0
  have h0' : (Submodule.Quotient.mk (1 : Yangian A d) :
      Yangian A d ⧸ vermaLeftIdeal A d μ) = 0 :=
    (vermaGen_def A d μ).symm.trans h0
  exact one_notMem_vermaLeftIdeal hA hd hsym μ ((Submodule.Quotient.mk_eq_zero _).mp h0')

/-- Every Verma module `VermaModule A d μ` over a finite-type symmetrizable `Yangian A d` is
nontrivial (via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem nontrivial_vermaModule_of_symm
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    Nontrivial (VermaModule A d μ) :=
  ⟨vermaGen A d μ, 0, vermaGen_ne_zero hA hd hsym μ⟩

/-- `vermaGen A d μ` is a highest-weight vector of weight `μ` for finite-type symmetrizable
`Yangian A d` and every weight `μ` (via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem isHighestWeightVector_vermaGen_of_symm
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    IsHighestWeightVector A d μ (vermaGen A d μ) :=
  isHighestWeightVector_vermaGen (vermaGen_ne_zero hA hd hsym μ)

/-- `vermaGen A d μ` never belongs to `maxProperSubmodule A d μ` for finite-type symmetrizable
`Yangian A d` (via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem vermaGen_notMem_maxProperSubmodule_of_symm
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    vermaGen A d μ ∉ maxProperSubmodule A d μ :=
  vermaGen_notMem_maxProperSubmodule
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_map ℂ)) hd
    (vermaGen_ne_zero hA hd hsym μ)

/-- `maxProperSubmodule A d μ` is the unique maximal proper submodule of `VermaModule A d μ` for
finite-type symmetrizable `Yangian A d` and every weight `μ`
(via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem isCoatom_maxProperSubmodule_of_symm
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    IsCoatom (maxProperSubmodule A d μ) :=
  isCoatom_maxProperSubmodule
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_map ℂ)) hd
    (vermaGen_ne_zero hA hd hsym μ)

/-- `IrreducibleQuot A d μ` is a simple `Yangian A d`-module for every weight `μ : ι → ℕ → ℂ` when
`(A, d)` is finite-type and symmetrizable (via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem isSimpleModule_irreducibleQuot_of_symm
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    IsSimpleModule (Yangian A d) (IrreducibleQuot A d μ) :=
  isSimpleModule_irreducibleQuot
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_map ℂ)) hd
    (vermaGen_ne_zero hA hd hsym μ)

/-- `irreducibleQuotGen A d μ` is a highest-weight vector of weight `μ` in `IrreducibleQuot A d μ`
for every weight `μ` when `(A, d)` is finite-type and symmetrizable
(via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem isHighestWeightVector_irreducibleQuotGen_of_symm
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    IsHighestWeightVector A d μ (irreducibleQuotGen A d μ) :=
  isHighestWeightVector_irreducibleQuotGen
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_map ℂ)) hd
    (vermaGen_ne_zero hA hd hsym μ)

/-- `IrreducibleQuot A d μ` is a highest-weight `Yangian A d`-module of weight `μ` for every weight
`μ` when `(A, d)` is finite-type and symmetrizable (via `PaperLib.Yangian.levendorskii_pbw`). -/
@[megatheorem_corollary]
theorem isHighestWeightModule_irreducibleQuot_of_symm
    (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    (hsym : ∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) (μ : ι → ℕ → ℂ) :
    IsHighestWeightModule A d (IrreducibleQuot A d μ) μ :=
  isHighestWeightModule_irreducibleQuot
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_map ℂ)) hd
    (vermaGen_ne_zero hA hd hsym μ)

end VermaNonvanishing

/-! ### Unconditional Root-Word Existence and Non-Vacuity Witness (under standard Lean axioms) -/

/-- Unconditional existence (under standard Lean axioms) of admissible root words `w` and
degree-`r` partitions `L` satisfying the root-word and partition hypotheses of
`levendorskii_pbw` for any finite-type Cartan matrix `A`. -/
theorem exists_rootWord_and_degPartition {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} (hA : A.IsFiniteCartan) :
    ∃ (w : PosRoot A → List ι) (L : PosRoot A → ℕ → List (ι × ℕ)),
      (∀ α, IsRootWord A α.1 (w α)) ∧
      (∀ α r, (L α r).map Prod.fst = w α ∧ ((L α r).map Prod.snd).sum = r) := by
  classical
  let w : PosRoot A → List ι := fun α ↦ Classical.choose (PosRoot.exists_isRootWord hA α)
  have hw : ∀ α, IsRootWord A α.1 (w α) :=
    fun α ↦ Classical.choose_spec (PosRoot.exists_isRootWord hA α)
  exact ⟨w, fun α r ↦ headDegPartition (w α) r, hw, fun α r ↦ headDegPartition_spec (hw α) r⟩

-- Joint-hypothesis non-degeneracy witness (under standard Lean axioms) on `A₂ = CartanMatrix.A 2`
-- with `d = (1, 1)` confirming all hypotheses of `levendorskii_pbw` are jointly satisfiable.
example :
    let A := CartanMatrix.A 2
    let d : Fin 2 → ℂ := fun _ ↦ 1
    A.IsFiniteCartan ∧ (∀ i, d i ≠ 0) ∧
      (∀ i j, d i * (A i j : ℂ) = d j * (A j i : ℂ)) ∧
      Nonempty (LinearOrder (PbwGenIndex (PosRoot A) (Fin 2))) ∧
      (∃ (w : PosRoot A → List (Fin 2)) (L : PosRoot A → ℕ → List (Fin 2 × ℕ)),
        (∀ α, IsRootWord A α.1 (w α)) ∧
        (∀ α r, (L α r).map Prod.fst = w α ∧ ((L α r).map Prod.snd).sum = r)) := by
  classical
  intro A d
  have hA : A.IsFiniteCartan := isFiniteCartan_a2
  have _ : Finite (PosRoot A) := finite_posRoot hA
  let _ : Fintype (PosRoot A) := Fintype.ofFinite (PosRoot A)
  let ePos := Fintype.equivFin (PosRoot A)
  let ordPos : LinearOrder (PosRoot A) := LinearOrder.lift' ePos ePos.injective
  let ordIdx : LinearOrder (PbwGenIndex (PosRoot A) (Fin 2)) :=
    @PbwGenIndex.stdLinearOrder (PosRoot A) (Fin 2) ordPos inferInstance
  refine ⟨hA, fun _ ↦ one_ne_zero, fun i j ↦ ?_, ⟨ordIdx⟩,
    exists_rootWord_and_degPartition hA⟩
  have hsymm : A i j = A j i := (CartanMatrix.A_isSymm 2).apply j i
  simp [d, hsymm]

end PaperLib.Yangian
