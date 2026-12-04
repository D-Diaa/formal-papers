module

public import PaperLib.GroupTheory.BassSerre.SubgroupTheorem
public import PaperLib.GroupTheory.Geometric.FreeProduct.Basic
public import PaperLib.GroupTheory.SmallCancellation.FreeProduct

import TauCeti.GroupTheory.CoprodI
import TauCeti.GroupTheory.DoubleCoset.Identity

/-!
# Double-Coset Representatives and Kurosh Decomposition in Free Products

Develops MacLane's right-coset and double-coset representative systems over indexed free products
`Monoid.CoprodI G`, together with a Bass–Serre double-coset Kurosh subgroup decomposition whose
identity double coset carries the trivial representative `s_{i, H G_i} = 1` simultaneously across
all factors `i : ι`, yielding the canonical free-factor splitting of `H ⊓ (of (i := i₀)).range`.

## Main declarations

* `PaperLib.Monoid.CoprodI.lastFactorIdx`, `PaperLib.Monoid.CoprodI.lastFactorIdx_def`,
  `PaperLib.Monoid.CoprodI.lastFactorIdx_one`, `PaperLib.Monoid.CoprodI.lastFactorIdx_eq_none_iff`,
  `PaperLib.Monoid.CoprodI.lastFactorIdx_of_ne_one`, `PaperLib.Monoid.CoprodI.toWord_mul_of_ne`,
  `PaperLib.Monoid.CoprodI.lastFactorIdx_mul_of_ne`,
  `PaperLib.Monoid.CoprodI.exists_strip_lastFactor`:
  trailing-syllable index in `Monoid.CoprodI G`, right-append normal forms, and stripping of the
  last factor-`i` syllable.
* `PaperLib.Subgroup.rightCosetMul`, `PaperLib.Subgroup.rightCosetMul_def`,
  `PaperLib.Subgroup.rightCosetMul_mk`, `PaperLib.Subgroup.rightCosetMul_one`,
  `PaperLib.Subgroup.rightCosetMul_mul`, `PaperLib.Subgroup.IsFactorCosetRep`,
  `PaperLib.Subgroup.isFactorCosetRep_def`, `PaperLib.Subgroup.isFactorCosetRep_iff`,
  `PaperLib.Subgroup.exists_isFactorCosetRep`: right-translation action on right cosets and
  existence of factor right-coset representative systems (`i`-systems).
* `PaperLib.Subgroup.IsDoubleRep`, `PaperLib.Subgroup.isDoubleRep_def`,
  `PaperLib.Subgroup.isDoubleRep_iff`, `PaperLib.Subgroup.existsUnique_isDoubleRep`,
  `PaperLib.Subgroup.doubleRep`, `PaperLib.Subgroup.doubleRep_spec`,
  `PaperLib.Subgroup.doubleRep_unique`, `PaperLib.Subgroup.doubleRep_one`,
  `PaperLib.Subgroup.doubleRep_one_conj_inf`: MacLane's unique `i`-double-coset representative
  and Kurosh's identity-double-coset property
  `doubleRep ... (DoubleCoset.mk H (of (i := i)).range 1) = 1`.
* `PaperLib.Monoid.CoprodI.baseCenter`, `PaperLib.Monoid.CoprodI.baseCenter_def`,
  `PaperLib.Monoid.CoprodI.baseOuter`, `PaperLib.Monoid.CoprodI.baseOuter_def`,
  `PaperLib.Monoid.CoprodI.baseDart`, `PaperLib.Monoid.CoprodI.baseDart_def`,
  `PaperLib.Monoid.CoprodI.stabilizer_baseCenter`, `PaperLib.Monoid.CoprodI.stabilizer_baseOuter`,
  `PaperLib.Monoid.CoprodI.quotientStarDarts`, `PaperLib.Monoid.CoprodI.quotientStarDarts_def`,
  `PaperLib.Monoid.CoprodI.rev_mem_quotientStarDarts`,
  `PaperLib.Monoid.CoprodI.isAcyclic_restrict_quotientStarDarts`,
  `PaperLib.Monoid.CoprodI.exists_spanningTree_quotientLift_baseOuter`: star tree vertices and
  darts in `Monoid.CoprodI.bassSerreGTree G` and coherent spanning-tree extension in the
  `H`-quotient.
* `PaperLib.Monoid.CoprodI.exists_internal_kurosh_doubleCoset`,
  `PaperLib.Subgroup.exists_isInternal_inf_of_range`,
  `PaperLib.Subgroup.nonempty_mulEquiv_of_isInternal_inf_of_range`: internal double-coset Kurosh
  decomposition of `H ≤ CoprodI G` with `s i (H G_i) = 1`, and the resulting binary free-factor
  splitting of `(H ⊓ (of (i := i₀)).range).subgroupOf H` in `H` (unique up to isomorphism).

## References

* S. MacLane, *A proof of the subgroup theorem for free products*, Mathematika 5 (1958), 13–19.
* A. G. Kurosh, *The Theory of Groups*, Vol. 2, §34.
* J.-P. Serre, *Trees*, Chapter I, §5.5.
-/

public section

open scoped Pointwise

universe u w

namespace PaperLib

namespace Monoid.CoprodI

open _root_.Monoid (CoprodI)
open _root_.Monoid.CoprodI

/-! ### 1. Last Syllable Index in `Monoid.CoprodI` -/

section LastFactorIdx

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- Index `some i` of the last syllable of `w : CoprodI G` in its canonical reduced word, or
`none` if `w = 1`. -/
@[expose] noncomputable def lastFactorIdx (w : CoprodI G) : Option ι :=
  ((toWord w).toList.getLast?).map Sigma.fst

/-- Definitional unfolding of `Monoid.CoprodI.lastFactorIdx`. -/
theorem lastFactorIdx_def (w : CoprodI G) :
    lastFactorIdx w = ((toWord w).toList.getLast?).map Sigma.fst := rfl

/-- The identity element has `lastFactorIdx 1 = none`. -/
@[simp, grind =] theorem lastFactorIdx_one : lastFactorIdx (1 : CoprodI G) = none := by
  rw [lastFactorIdx_def, toWord_one, Word.empty_toList]; rfl

/-- An element of `CoprodI G` has `lastFactorIdx w = none` iff `w = 1`. -/
@[simp, grind =] theorem lastFactorIdx_eq_none_iff {w : CoprodI G} :
    lastFactorIdx w = none ↔ w = 1 := by
  rw [lastFactorIdx_def, Option.map_eq_none_iff, List.getLast?_eq_none_iff, ← wordLen_eq_zero_iff,
    wordLen_def, List.length_eq_zero_iff]

/-- A non-identity factor element `of g` (`g : G i`, `g ≠ 1`) has `lastFactorIdx (of g) = some i`.
-/
@[simp, grind =] theorem lastFactorIdx_of_ne_one {i : ι} {g : G i} (hg : g ≠ 1) :
    lastFactorIdx (of g : CoprodI G) = some i := by
  rw [lastFactorIdx_def, toWord_of_ne_one hg]; rfl

/-- Multiplying `w` on the right by a non-identity letter `of a` (`a : G i`) appends `⟨i, a⟩` to
`(toWord w).toList` whenever `w = 1` or `lastFactorIdx w ≠ some i`. -/
theorem toWord_mul_of_ne {w : CoprodI G} {i : ι} (hw : w = 1 ∨ lastFactorIdx w ≠ some i)
    {a : G i} (ha : a ≠ 1) :
    (toWord (w * of a)).toList = (toWord w).toList ++ [⟨i, a⟩] := by
  let wd : Word G :=
    { toList := (toWord w).toList ++ [⟨i, a⟩]
      ne_one := fun l hl ↦ by
        simp only [List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact (toWord w).ne_one l hl
        · exact ha
      chain_ne := by
        refine List.IsChain.append (toWord w).chain_ne (List.isChain_singleton _) fun x hx y hy ↦ ?_
        simp only [List.head?_cons, Option.mem_some_iff] at hy
        subst hy
        have hlast : lastFactorIdx w = some x.1 := by
          rw [lastFactorIdx_def, Option.mem_def.mp hx]; rfl
        rcases hw with rfl | hne
        · rw [lastFactorIdx_one] at hlast; cases hlast
        · exact fun hxi ↦ hne (hlast.trans (congrArg some hxi)) }
  have hprod : wd.prod = w * of a := by
    simp only [wd, Word.prod, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    exact congrArg (· * of a) (prod_toWord w)
  have htoW : toWord (w * of a) = wd := toWord_eq_iff.mpr hprod
  rw [htoW]

/-- Multiplying `w` on the right by a non-identity letter `of a` (`a : G i`) gives
`lastFactorIdx (w * of a) = some i` whenever `w = 1` or `lastFactorIdx w ≠ some i`. -/
theorem lastFactorIdx_mul_of_ne {w : CoprodI G} {i : ι} (hw : w = 1 ∨ lastFactorIdx w ≠ some i)
    {a : G i} (ha : a ≠ 1) :
    lastFactorIdx (w * of a) = some i := by
  rw [lastFactorIdx_def, toWord_mul_of_ne hw ha,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  rfl

/-- Stripping the last syllable from factor `i`: every `u : CoprodI G` factors as `u = s * of a`
with `a : G i` and `s = 1 ∨ lastFactorIdx s ≠ some i`. -/
theorem exists_strip_lastFactor (u : CoprodI G) (i : ι) :
    ∃ (s : CoprodI G) (a : G i), u = s * of a ∧ (s = 1 ∨ lastFactorIdx s ≠ some i) := by
  classical
  by_cases hlast : lastFactorIdx u = some i
  · have hlast' : ((toWord u).toList.getLast?).map Sigma.fst = some i := by
      rwa [← lastFactorIdx_def]
    obtain ⟨x, hx, hxi⟩ := Option.map_eq_some_iff.mp hlast'
    have hne : (toWord u).toList ≠ [] := by
      intro hnil; rw [hnil, List.getLast?_nil] at hx; cases hx
    have hsplit : (toWord u).toList = (toWord u).toList.dropLast ++ [x] := by
      rw [Option.mem_def.mp (List.getLast?_eq_some_getLast hne)] at hx
      cases hx
      exact (List.dropLast_append_getLast hne).symm
    obtain ⟨s, v, hs, hv, huv, -⟩ := wordLen_append_of_word hsplit
    rcases x with ⟨j, a⟩
    dsimp only at hxi
    subst hxi
    have hv_eq : v = of a := by
      rw [← prod_toWord v]; simp [Word.prod, hv]
    refine ⟨s, a, ?_, ?_⟩
    · rw [← prod_toWord u, huv, hv_eq]
    · by_cases hnil : (toWord u).toList.dropLast = []
      · left
        exact wordLen_eq_zero_iff.mp (by rw [wordLen_def, hs, hnil]; rfl)
      · right
        cases hy : (toWord u).toList.dropLast.getLast? with
        | none => exact False.elim (hnil (List.getLast?_eq_none_iff.mp hy))
        | some y =>
          have hyi : y.1 ≠ j := by
            have hch : ((toWord u).toList.dropLast ++ [(⟨j, a⟩ : Σ k, G k)]).IsChain
                (fun p q : Σ k, G k ↦ p.1 ≠ q.1) :=
              hsplit ▸ (toWord u).chain_ne
            exact (List.isChain_append.mp hch).2.2 y hy (⟨j, a⟩ : Σ k, G k) rfl
          rw [lastFactorIdx_def, hs, hy]
          exact fun heq ↦ hyi (Option.some.inj heq)
  · exact ⟨u, 1, by simp, Or.inr hlast⟩

private theorem eq_of_mul_of_eq_mul_of {i : ι} {s₁ s₂ : CoprodI G}
    (hs₁ : s₁ = 1 ∨ lastFactorIdx s₁ ≠ some i) (hs₂ : s₂ = 1 ∨ lastFactorIdx s₂ ≠ some i)
    {a₁ a₂ : G i} (heq : s₁ * of a₁ = s₂ * of a₂) : s₁ = s₂ ∧ a₁ = a₂ := by
  have hidx_ne : ∀ {s : CoprodI G}, (s = 1 ∨ lastFactorIdx s ≠ some i) →
      lastFactorIdx s ≠ some i := fun h ↦ by
    rcases h with rfl | h
    · simp
    · exact h
  by_cases ha₁ : a₁ = 1
  · subst ha₁
    rw [map_one, mul_one] at heq
    by_cases ha₂ : a₂ = 1
    · subst ha₂; rw [map_one, mul_one] at heq; exact ⟨heq, rfl⟩
    · exfalso
      have hidx₂ : lastFactorIdx (s₂ * of a₂) = some i := lastFactorIdx_mul_of_ne hs₂ ha₂
      rw [← heq] at hidx₂
      exact hidx_ne hs₁ hidx₂
  · by_cases ha₂ : a₂ = 1
    · subst ha₂
      rw [map_one, mul_one] at heq
      have hidx₁ : lastFactorIdx (s₁ * of a₁) = some i := lastFactorIdx_mul_of_ne hs₁ ha₁
      rw [heq] at hidx₁
      exact False.elim (hidx_ne hs₂ hidx₁)
    · have hlist := congrArg (fun w : CoprodI G ↦ (toWord w).toList) heq
      rw [toWord_mul_of_ne hs₁ ha₁, toWord_mul_of_ne hs₂ ha₂] at hlist
      have hinj := List.append_inj' hlist rfl
      refine ⟨toWord_injective (Word.ext hinj.1), ?_⟩
      have hpair : (⟨i, a₁⟩ : Σ j, G j) = ⟨i, a₂⟩ := (List.cons.inj hinj.2).1
      exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2

end LastFactorIdx

end Monoid.CoprodI

/-! ### 2. Factor Right-Coset Representative Systems and MacLane's Unique `i`-Double Representative
-/

namespace Subgroup

section FactorCosetAndDoubleRep

open _root_.Monoid (CoprodI)
open _root_.Monoid.CoprodI
open PaperLib.Monoid.CoprodI

/-- Right translation on the right-coset space `Quotient (QuotientGroup.rightRel H)`, sending
`⟦x⟧ ↦ ⟦x * g⟧`. -/
@[expose] def rightCosetMul {G : Type*} [Group G] (H : _root_.Subgroup G)
    (C : Quotient (QuotientGroup.rightRel H)) (g : G) :
    Quotient (QuotientGroup.rightRel H) :=
  Quotient.map' (· * g) (fun _ _ hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    simpa [mul_assoc] using hab) C

/-- Definitional unfolding of `Subgroup.rightCosetMul`. -/
theorem rightCosetMul_def {G : Type*} [Group G] (H : _root_.Subgroup G)
    (C : Quotient (QuotientGroup.rightRel H)) (g : G) :
    rightCosetMul H C g = Quotient.map' (· * g) (fun _ _ hab ↦ by
      rw [QuotientGroup.rightRel_apply] at hab ⊢
      simpa [mul_assoc] using hab) C := rfl

/-- Evaluating `H.rightCosetMul` on a right-coset class `Quotient.mk'' x` gives
`Quotient.mk'' (x * g)`. -/
@[simp, grind =] theorem rightCosetMul_mk {G : Type*} [Group G] (H : _root_.Subgroup G) (x g : G) :
    rightCosetMul H (Quotient.mk'' x) g = Quotient.mk'' (x * g) := rfl

/-- Right translation by `1` acts trivially on `Quotient (QuotientGroup.rightRel H)`. -/
@[simp, grind =] theorem rightCosetMul_one {G : Type*} [Group G] (H : _root_.Subgroup G)
    (C : Quotient (QuotientGroup.rightRel H)) : rightCosetMul H C 1 = C := by
  induction C using Quotient.inductionOn' with | h x => simp

/-- Right translation on `Quotient (QuotientGroup.rightRel H)` satisfies
`H.rightCosetMul (H.rightCosetMul C g₁) g₂ = H.rightCosetMul C (g₁ * g₂)`. -/
@[simp, grind =] theorem rightCosetMul_mul {G : Type*} [Group G] (H : _root_.Subgroup G)
    (C : Quotient (QuotientGroup.rightRel H)) (g₁ g₂ : G) :
    rightCosetMul H (rightCosetMul H C g₁) g₂ = rightCosetMul H C (g₁ * g₂) := by
  induction C using Quotient.inductionOn' with | h x => simp [mul_assoc]

private lemma mem_smul_range_of_iff {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    {i : ι} {s x : CoprodI G} :
    x ∈ s • ((_root_.Monoid.CoprodI.of (M := G) (i := i)).range : Set (CoprodI G)) ↔
      ∃ a : G i, x = s * _root_.Monoid.CoprodI.of a := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, MonoidHom.mem_range]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, mul_inv_cancel_left]⟩,
    fun ⟨a, ha⟩ ↦ ⟨a, by rw [ha, inv_mul_cancel_left]⟩⟩

/-- An `i`-system of right-coset representatives for `H ≤ CoprodI G`: a section `R` of
`Quotient.mk''` with `R ⟦1⟧ = 1` such that right-multiplying any coset `C` by `of a` (`a : G i`)
keeps `R` inside the same left `(of (i := i)).range`-coset. -/
@[expose] def IsFactorCosetRep {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι) (R : Quotient (QuotientGroup.rightRel H) →
      CoprodI G) :
    Prop :=
  (∀ C, Quotient.mk'' (R C) = C) ∧
  R (Quotient.mk'' 1) = 1 ∧
  ∀ C (a : G i),
    R (rightCosetMul H C (of a)) ∈
      (R C) • ((_root_.Monoid.CoprodI.of (M := G) (i := i)).range : Set (CoprodI G))

/-- Definitional unfolding of `Subgroup.IsFactorCosetRep`. -/
theorem isFactorCosetRep_def {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι) (R : Quotient (QuotientGroup.rightRel H) →
      CoprodI G) :
    IsFactorCosetRep H i R =
      ((∀ C, Quotient.mk'' (R C) = C) ∧
       R (Quotient.mk'' 1) = 1 ∧
       ∀ C (a : G i),
         R (rightCosetMul H C (of a)) ∈
           (R C) • ((_root_.Monoid.CoprodI.of (M := G) (i := i)).range : Set (CoprodI G))) := rfl

/-- Characterization of `Subgroup.IsFactorCosetRep`. -/
@[grind =] theorem isFactorCosetRep_iff {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι) (R : Quotient (QuotientGroup.rightRel H) →
      CoprodI G) :
    IsFactorCosetRep H i R ↔
      (∀ C, Quotient.mk'' (R C) = C) ∧
      R (Quotient.mk'' 1) = 1 ∧
      ∀ C (a : G i),
        R (rightCosetMul H C (of a)) ∈
          (R C) • ((_root_.Monoid.CoprodI.of (M := G) (i := i)).range : Set (CoprodI G)) := Iff.rfl

/-- Every subgroup `H ≤ CoprodI G` and factor index `i : ι` admits a factor right-coset
representative system `R` (`IsFactorCosetRep H i R`). -/
theorem exists_isFactorCosetRep {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι) :
    ∃ R : Quotient (QuotientGroup.rightRel H) → CoprodI G, IsFactorCosetRep H i R := by
  classical
  let K : _root_.Subgroup (CoprodI G) := (_root_.Monoid.CoprodI.of (M := G) (i := i)).range
  let repDC : DoubleCoset.Quotient (H : Set (CoprodI G)) K → CoprodI G := fun D ↦
    if D = DoubleCoset.mk H K 1 then 1 else D.out
  have hrepDC_mk : ∀ D, DoubleCoset.mk H K (repDC D) = D := fun D ↦ by
    dsimp only [repDC]
    split_ifs with h
    · exact h.symm
    · exact DoubleCoset.out_eq' D
  let dcOfCoset : Quotient (QuotientGroup.rightRel H) →
      DoubleCoset.Quotient (H : Set (CoprodI G)) K :=
    Quotient.lift (fun x ↦ DoubleCoset.mk H K x) fun x y hxy ↦ by
      change QuotientGroup.rightRel H x y at hxy
      rw [QuotientGroup.rightRel_apply] at hxy
      exact DoubleCoset.eq.mpr ⟨y * x⁻¹, hxy, 1, K.one_mem, by simp⟩
  have hdc_mul : ∀ C (a : G i), dcOfCoset (rightCosetMul H C (of a)) = dcOfCoset C := fun C a ↦ by
    induction C using Quotient.inductionOn' with | h x =>
    exact DoubleCoset.mk_mul_mem (H := H) (K := K) ⟨of a, a, rfl⟩ x
  have hex : ∀ C : Quotient (QuotientGroup.rightRel H),
      ∃ k ∈ K, (Quotient.mk'' (repDC (dcOfCoset C) * k) :
        Quotient (QuotientGroup.rightRel H)) = C := fun C ↦ by
    have hmk : DoubleCoset.mk H K (repDC (dcOfCoset C)) = DoubleCoset.mk H K C.out := by
      rw [hrepDC_mk]
      conv_lhs => rw [← Quotient.out_eq' C]
      rfl
    obtain ⟨h, hh, k, hk, hEq⟩ := DoubleCoset.eq.mp hmk
    refine ⟨k, hk, ?_⟩
    rw [← Quotient.out_eq' C]
    refine Quotient.sound' (QuotientGroup.rightRel_apply.mpr ?_)
    have heq' : C.out * (repDC (dcOfCoset C) * k)⁻¹ = h := by
      rw [hEq]; group
    rw [Quotient.out_eq' C, heq']
    exact hh
  let R : Quotient (QuotientGroup.rightRel H) → CoprodI G := fun C ↦
    if C = Quotient.mk'' 1 then 1 else repDC (dcOfCoset C) * (hex C).choose
  have hR_mem : ∀ C, R C ∈ repDC (dcOfCoset C) • (K : Set (CoprodI G)) := fun C ↦ by
    dsimp only [R]
    split_ifs with hC
    · subst hC
      have hdc1 : dcOfCoset (Quotient.mk'' 1) = DoubleCoset.mk H K 1 := rfl
      rw [hdc1]
      dsimp only [repDC]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Set.mem_smul_set_iff_inv_smul_mem,
        smul_eq_mul, inv_one, mul_one]
      exact K.one_mem
    · rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel_left]
      exact (hex C).choose_spec.1
  refine ⟨R, fun C ↦ ?_, ?_, fun C a ↦ ?_⟩
  · dsimp only [R]
    split_ifs with hC
    · exact hC.symm
    · exact (hex C).choose_spec.2
  · simp [R]
  · have hk₁ : (repDC (dcOfCoset C))⁻¹ * R C ∈ K := by
      simpa [smul_eq_mul] using Set.mem_smul_set_iff_inv_smul_mem.mp (hR_mem C)
    have hk₂ : (repDC (dcOfCoset C))⁻¹ * R (rightCosetMul H C (of a)) ∈ K := by
      rw [← hdc_mul C a]
      simpa [smul_eq_mul] using
        Set.mem_smul_set_iff_inv_smul_mem.mp (hR_mem (rightCosetMul H C (of a)))
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
    have heq : (R C)⁻¹ * R (rightCosetMul H C (of a)) =
        ((repDC (dcOfCoset C))⁻¹ * R C)⁻¹ *
          ((repDC (dcOfCoset C))⁻¹ * R (rightCosetMul H C (of a))) := by
      group
    rw [heq]
    exact K.mul_mem (K.inv_mem hk₁) hk₂

/-- MacLane's `i`-double-coset representative predicate: `s` represents the double coset `D` in
`H \ CoprodI G / G_i`, agrees modulo `G_i` on the right with `R C` for every right coset `C ⊆ D`,
and has no trailing factor-`i` syllable (`s = 1 ∨ lastFactorIdx s ≠ some i`). -/
@[expose] def IsDoubleRep {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (D : DoubleCoset.Quotient (H : Set (CoprodI G))
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range)
    (s : CoprodI G) : Prop :=
  DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range s = D ∧
  (∀ C,
    (∀ x, Quotient.mk'' x = C →
      DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range x = D) →
    R C ∈ s • ((_root_.Monoid.CoprodI.of (M := G) (i := i)).range : Set (CoprodI G))) ∧
  (s = 1 ∨ PaperLib.Monoid.CoprodI.lastFactorIdx s ≠ some i)

/-- Definitional unfolding of `Subgroup.IsDoubleRep`. -/
theorem isDoubleRep_def {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (D : DoubleCoset.Quotient (H : Set (CoprodI G))
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range)
    (s : CoprodI G) :
    IsDoubleRep H i R D s =
      (DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range s = D ∧
       (∀ C,
         (∀ x, Quotient.mk'' x = C →
           DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range x = D) →
         R C ∈ s • ((_root_.Monoid.CoprodI.of (M := G) (i := i)).range : Set (CoprodI G))) ∧
       (s = 1 ∨ PaperLib.Monoid.CoprodI.lastFactorIdx s ≠ some i)) := rfl

/-- Characterization of `Subgroup.IsDoubleRep`. -/
@[grind =] theorem isDoubleRep_iff {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (D : DoubleCoset.Quotient (H : Set (CoprodI G))
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range)
    (s : CoprodI G) :
    IsDoubleRep H i R D s ↔
      DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range s = D ∧
      (∀ C,
        (∀ x, Quotient.mk'' x = C →
          DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range x = D) →
        R C ∈ s • ((_root_.Monoid.CoprodI.of (M := G) (i := i)).range : Set (CoprodI G))) ∧
      (s = 1 ∨ PaperLib.Monoid.CoprodI.lastFactorIdx s ≠ some i) := Iff.rfl

/-- **MacLane's Double-Coset Lemma**: given an `i`-system `R` for `H ≤ CoprodI G`, every double
coset `D` in `H \ CoprodI G / G_i` admits a unique `i`-double-coset representative
`s : CoprodI G` satisfying `IsDoubleRep H i R D s`. -/
theorem existsUnique_isDoubleRep {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (hR : IsFactorCosetRep H i R)
    (D : DoubleCoset.Quotient (H : Set (CoprodI G))
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range) :
    ∃! s : CoprodI G, IsDoubleRep H i R D s := by
  let K : _root_.Subgroup (CoprodI G) := (_root_.Monoid.CoprodI.of (M := G) (i := i)).range
  let C₀ : Quotient (QuotientGroup.rightRel H) := Quotient.mk'' D.out
  obtain ⟨s, a, hRC₀, hs_last⟩ := PaperLib.Monoid.CoprodI.exists_strip_lastFactor (R C₀) i
  have hs_dc : DoubleCoset.mk H K s = D := by
    have h1 : DoubleCoset.mk H K (R C₀) = D := by
      have hrel : QuotientGroup.rightRel H D.out (R C₀) := Quotient.exact' (hR.1 C₀).symm
      obtain ⟨h, hh, hEq⟩ : ∃ h ∈ H, R C₀ = h * D.out :=
        ⟨R C₀ * D.out⁻¹, QuotientGroup.rightRel_apply.mp hrel, by simp⟩
      rw [hEq, DoubleCoset.mk_mem_mul ⟨h, hh⟩, DoubleCoset.out_eq']
    rw [← h1, hRC₀, DoubleCoset.mk_mul_mem (H := H) (K := K) ⟨of a, a, rfl⟩]
  have hs_all : ∀ C, (∀ x, Quotient.mk'' x = C → DoubleCoset.mk H K x = D) →
      R C ∈ s • (K : Set (CoprodI G)) := fun C hC ↦ by
    have hDC : DoubleCoset.mk H K (R C) = DoubleCoset.mk H K (R C₀) := by
      rw [hC (R C) (hR.1 C)]
      have hrel : QuotientGroup.rightRel H D.out (R C₀) := Quotient.exact' (hR.1 C₀).symm
      rw [QuotientGroup.rightRel_apply] at hrel
      rw [← DoubleCoset.out_eq' D]
      exact (DoubleCoset.eq.mpr ⟨D.out * (R C₀)⁻¹, by simpa using H.inv_mem hrel,
        1, K.one_mem, by simp⟩).symm
    obtain ⟨h, hh, k, ⟨b, rfl⟩, hEq⟩ := DoubleCoset.eq.mp hDC.symm
    have hC_eq : C = rightCosetMul H C₀ (of b) := by
      rw [← hR.1 C, ← hR.1 C₀, rightCosetMul_mk, Quotient.eq'', QuotientGroup.rightRel_apply]
      have heq' : R C₀ * of b * (R C)⁻¹ = h⁻¹ := by rw [hEq]; group
      rw [heq']
      exact H.inv_mem hh
    rw [hC_eq]
    obtain ⟨c, hc⟩ := mem_smul_range_of_iff.mp (hR.2.2 C₀ b)
    exact mem_smul_range_of_iff.mpr ⟨a * c, by rw [hc, hRC₀, map_mul, mul_assoc]⟩
  refine ⟨s, ⟨hs_dc, hs_all, hs_last⟩, fun s' hs' ↦ ?_⟩
  let Cs : Quotient (QuotientGroup.rightRel H) := Quotient.mk'' s
  have hCs : ∀ x, Quotient.mk'' x = Cs → DoubleCoset.mk H K x = D := fun x hx ↦ by
    have hrel : QuotientGroup.rightRel H s x := Quotient.exact' hx.symm
    rw [QuotientGroup.rightRel_apply] at hrel
    rw [← hs_dc]
    exact (DoubleCoset.eq.mpr ⟨x * s⁻¹, hrel, 1, K.one_mem, by simp⟩).symm
  obtain ⟨a₁, ha₁⟩ := mem_smul_range_of_iff.mp (hs'.2.1 Cs hCs)
  obtain ⟨a₂, ha₂⟩ := mem_smul_range_of_iff.mp (hs_all Cs hCs)
  exact (eq_of_mul_of_eq_mul_of hs'.2.2 hs_last (ha₁.symm.trans ha₂)).1

/-- Canonical `i`-double-coset representative `s_{i, D}` associated to an `i`-system `R` via
MacLane's lemma `existsUnique_isDoubleRep`. -/
noncomputable def doubleRep {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (hR : IsFactorCosetRep H i R)
    (D : DoubleCoset.Quotient (H : Set (CoprodI G))
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range) :
    CoprodI G :=
  (existsUnique_isDoubleRep H i R hR D).exists.choose

/-- `H.doubleRep i R hR D` satisfies `H.IsDoubleRep i R D`. -/
theorem doubleRep_spec {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (hR : IsFactorCosetRep H i R)
    (D : DoubleCoset.Quotient (H : Set (CoprodI G))
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range) :
    IsDoubleRep H i R D (doubleRep H i R hR D) :=
  (existsUnique_isDoubleRep H i R hR D).exists.choose_spec

/-- Any `s` satisfying `H.IsDoubleRep i R D s` equals `H.doubleRep i R hR D`. -/
theorem doubleRep_unique {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (hR : IsFactorCosetRep H i R)
    (D : DoubleCoset.Quotient (H : Set (CoprodI G))
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range)
    {s : CoprodI G} (hs : IsDoubleRep H i R D s) :
    s = doubleRep H i R hR D :=
  (existsUnique_isDoubleRep H i R hR D).unique hs (doubleRep_spec H i R hR D)

/-- **Kurosh's Identity Double-Coset Lemma**: for every `i`-system `R`, the `i`-double
representative of the identity double coset `H · 1 · G_i` is `1`. -/
theorem doubleRep_one {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (hR : IsFactorCosetRep H i R) :
    doubleRep H i R hR (DoubleCoset.mk H
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range 1) = 1 := by
  symm
  refine doubleRep_unique H i R hR _ ⟨rfl, fun C hC ↦ ?_, Or.inl rfl⟩
  have hdc : DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range (R C) =
      DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range 1 := hC (R C) (hR.1 C)
  obtain ⟨h, hh, k, ⟨a, rfl⟩, hEq⟩ :=
    (TauCeti.doubleCosetMk_eq_mk_one_iff H _ (R C)).mp hdc
  have hC_eq : C = rightCosetMul H (Quotient.mk'' 1) (of a) := by
    rw [← hR.1 C, rightCosetMul_mk, one_mul, Quotient.eq'', QuotientGroup.rightRel_apply]
    change h * of a = R C at hEq
    have heq' : of a * (R C)⁻¹ = h⁻¹ := by rw [← hEq]; group
    rw [heq']
    exact H.inv_mem hh
  rw [hC_eq]
  have hmem := hR.2.2 (Quotient.mk'' 1) a
  rwa [hR.2.1] at hmem

/-- Conjugating `(of (i := i)).range` by `H.doubleRep i R hR (DoubleCoset.mk H _ 1)` and
intersecting with `H` recovers `H ⊓ (of (i := i)).range`. -/
theorem doubleRep_one_conj_inf {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i : ι)
    (R : Quotient (QuotientGroup.rightRel H) → CoprodI G)
    (hR : IsFactorCosetRep H i R) :
    H ⊓ MulAut.conj (doubleRep H i R hR
        (DoubleCoset.mk H (_root_.Monoid.CoprodI.of (M := G) (i := i)).range 1)) •
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range =
      H ⊓ (_root_.Monoid.CoprodI.of (M := G) (i := i)).range := by
  rw [doubleRep_one H i R hR, map_one, one_smul]

end FactorCosetAndDoubleRep

end Subgroup

/-! ### 3. Bass–Serre Double-Coset Kurosh Decomposition with `s_{i, H G_i} = 1` -/

namespace Monoid.CoprodI

open _root_.Monoid (CoprodI)
open _root_.Monoid.CoprodI
open TauCeti

section StarBassSerreKurosh

variable {ι : Type u} (G : ι → Type w) [∀ i, Group (G i)]

/-- Canonical base central vertex of `Monoid.CoprodI.bassSerreGTree G` lying over `none`. -/
@[expose] def baseCenter : (bassSerreGTree G).V :=
  (starGraphOfGroups G).bassSerreBaseVertex (none : (starSerreGraph ι).V)

/-- Definitional unfolding of `Monoid.CoprodI.baseCenter`. -/
theorem baseCenter_def :
    baseCenter G = (starGraphOfGroups G).bassSerreBaseVertex (none : (starSerreGraph ι).V) := rfl

/-- Canonical outer vertex of `Monoid.CoprodI.bassSerreGTree G` over `some i` obtained by
traversing the base star dart `(i, false)` from `none` to `some i`. -/
@[expose] def baseOuter (i : ι) : (bassSerreGTree G).V :=
  (starGraphOfGroups G).bassSerreVertexMk (none : (starSerreGraph ι).V)
    (GraphOfGroups.Path.ofDart ((starSerreGraph ι).dart (i, false)))

/-- Definitional unfolding of `Monoid.CoprodI.baseOuter`. -/
theorem baseOuter_def (i : ι) :
    baseOuter G i = (starGraphOfGroups G).bassSerreVertexMk (none : (starSerreGraph ι).V)
      (GraphOfGroups.Path.ofDart ((starSerreGraph ι).dart (i, false))) := rfl

/-- Canonical base dart of `Monoid.CoprodI.bassSerreGTree G` from `baseCenter G` to
`baseOuter G i`. -/
@[expose] def baseDart (i : ι) : (bassSerreGTree G).E :=
  (starGraphOfGroups G).bassSerreDartMk (none : (starSerreGraph ι).V) (i, false) .nil

/-- Definitional unfolding of `Monoid.CoprodI.baseDart`. -/
theorem baseDart_def (i : ι) :
    baseDart G i =
      (starGraphOfGroups G).bassSerreDartMk (none : (starSerreGraph ι).V) (i, false) .nil := rfl

/-- The source of `baseDart G i` in `bassSerreGTree G` is `baseCenter G`. -/
@[simp, grind =] theorem bassSerreGTree_src_baseDart (i : ι) :
    (bassSerreGTree G).src (baseDart G i) = baseCenter G := by
  let b₀ : (starSerreGraph ι).V := none
  rw [baseDart_def, baseCenter_def]
  change ((starGraphOfGroups G).bassSerreGraph b₀).src
    ((starGraphOfGroups G).bassSerreDartMk b₀ (i, false) .nil) =
    (starGraphOfGroups G).bassSerreBaseVertex b₀
  rw [(starGraphOfGroups G).bassSerreBaseVertex_def]
  exact (starGraphOfGroups G).bassSerreGraph_src_mk b₀ (i, false) .nil

/-- The target of `baseDart G i` in `bassSerreGTree G` is `baseOuter G i`. -/
@[simp, grind =] theorem bassSerreGTree_tgt_baseDart (i : ι) :
    (bassSerreGTree G).tgt (baseDart G i) = baseOuter G i := by
  let b₀ : (starSerreGraph ι).V := none
  rw [baseDart_def, baseOuter_def]
  change ((starGraphOfGroups G).bassSerreGraph b₀).tgt
    ((starGraphOfGroups G).bassSerreDartMk b₀ (i, false) .nil) =
    (starGraphOfGroups G).bassSerreVertexMk b₀
      (GraphOfGroups.Path.ofDart ((starSerreGraph ι).dart (i, false)))
  refine ((starGraphOfGroups G).bassSerreGraph_tgt_mk b₀ (i, false) .nil).trans ?_
  refine congrArg ((starGraphOfGroups G).bassSerreVertexMk b₀) ?_
  exact ((GraphOfGroups.Path.comp_ofDart Quiver.Path.nil
    ((starSerreGraph ι).dart (i, false))).symm).trans (Quiver.Path.nil_comp _)

/-- The projection of `baseCenter G` to `starSerreGraph ι` is `none`. -/
@[simp, grind =] theorem bassSerreProj_mapV_baseCenter :
    ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV (baseCenter G) =
      none := by
  rw [baseCenter_def]
  exact (starGraphOfGroups G).bassSerreProj_mapV_base none

/-- The projection of `baseOuter G i` to `starSerreGraph ι` is `some i`. -/
@[simp, grind =] theorem bassSerreProj_mapV_baseOuter (i : ι) :
    ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV (baseOuter G i) =
      some i := by
  rw [baseOuter_def]
  exact (starGraphOfGroups G).bassSerreProj_mapV_mk none _

/-- The stabilizer of `baseCenter G` in `CoprodI G` is trivial (`⊥`). -/
@[simp, grind =] theorem stabilizer_baseCenter :
    MulAction.stabilizer (CoprodI G) (baseCenter G) = ⊥ :=
  stabilizer_bassSerreGTree_vertex_of_mapV_eq_none G (bassSerreProj_mapV_baseCenter G)

/-- The stabilizer of `baseOuter G i` in `CoprodI G` is `(of (M := G) (i := i)).range`. -/
@[simp, grind =] theorem stabilizer_baseOuter (i : ι) :
    MulAction.stabilizer (CoprodI G) (baseOuter G i) =
      (_root_.Monoid.CoprodI.of (M := G) (i := i)).range := by
  let T₀ := SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree ι)
  let b₀ : (starSerreGraph ι).V := none
  let vᵢ : (starSerreGraph ι).V := some i
  let φ := (T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G)).trans (starπ₁TreeEquivCoprodI G)
  let pᵢ : (starGraphOfGroups G).Path ⟨b₀⟩ ⟨vᵢ⟩ :=
    GraphOfGroups.Path.ofDart ((starSerreGraph ι).dart (i, false))
  let xᵢ : ((starGraphOfGroups G).bassSerreGTree b₀).V := baseOuter G i
  have hconv : MulAction.stabilizer (CoprodI G) (baseOuter G i) =
      (@MulAction.stabilizer (GraphOfGroups.π₁ (starGraphOfGroups G) b₀)
        ((starGraphOfGroups G).bassSerreGTree b₀).V _
        ((starGraphOfGroups G).bassSerreGTree b₀).instMulActionV xᵢ).map
          φ.toMonoidHom :=
    GTree.stabilizer_congrGroup_vertex ((starGraphOfGroups G).bassSerreGTree b₀) φ xᵢ
  have hstab : @MulAction.stabilizer (GraphOfGroups.π₁ (starGraphOfGroups G) b₀)
      ((starGraphOfGroups G).bassSerreGTree b₀).V _
      ((starGraphOfGroups G).bassSerreGTree b₀).instMulActionV xᵢ =
      (GraphOfGroups.π₁.vertexHom pᵢ).range := by
    ext γ
    exact ((starGraphOfGroups G).mem_stabilizer_bassSerreGTree_vertex_iff b₀ xᵢ γ).trans
      (by
        change γ ∈ MulAction.stabilizer (GraphOfGroups.π₁ (starGraphOfGroups G) b₀)
          ((starGraphOfGroups G).bassSerreVertexMk b₀ pᵢ) ↔ _
        rw [(starGraphOfGroups G).stabilizer_bassSerreVertexMk b₀ pᵢ])
  have hφ : ∀ u : G i, φ (GraphOfGroups.π₁.vertexHom pᵢ u) = CoprodI.of (M := G) (i := i) u :=
    fun u ↦ by
      let u' : (starGraphOfGroups G).vertexGroup vᵢ := u
      have h1 : T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G) (GraphOfGroups.π₁.vertexHom pᵢ u') =
          GraphOfGroups.π₁Tree.of T₀.darts vᵢ u' := by
        rw [T₀.π₁Equivπ₁Tree_vertexHom]
        have hp : pᵢ.toπ₁Tree T₀.darts = 1 := by
          dsimp only [pᵢ]
          refine (GraphOfGroups.Path.toπ₁Tree_ofDart (𝔸 := starGraphOfGroups G) T₀.darts
            ((starSerreGraph ι).dart (i, false))).trans ?_
          exact GraphOfGroups.π₁Tree.edge_eq_one
            (by rw [SerreGraph.spanningTreeOfIsTree_darts]; trivial)
        rw [hp, one_mul, inv_one, mul_one]
      have h2 : φ (GraphOfGroups.π₁.vertexHom pᵢ u) =
          starπ₁TreeEquivCoprodI G (GraphOfGroups.π₁Tree.of T₀.darts vᵢ u') :=
        congrArg (starπ₁TreeEquivCoprodI G) h1
      rw [h2]
      exact starπ₁TreeEquivCoprodI_of_some G i u
  rw [hconv, hstab]
  ext z
  simp only [_root_.Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MonoidHom.mem_range]
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨GraphOfGroups.π₁.vertexHom pᵢ u, ⟨u, rfl⟩, hu ▸ hφ u⟩⟩
  rintro ⟨_, ⟨u, rfl⟩, rfl⟩
  exact ⟨u, (hφ u).symm⟩

private theorem bassSerreProj_mapV_smul (g : CoprodI G) (x : (bassSerreGTree G).V) :
    ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV (g • x) =
      ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV x := by
  let T₀ := SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree ι)
  let b₀ : (starSerreGraph ι).V := none
  let φ := (T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G)).trans (starπ₁TreeEquivCoprodI G)
  let x' : ((starGraphOfGroups G).bassSerreGraph b₀).V := x
  change ((starGraphOfGroups G).bassSerreProj b₀).mapV
    ((starGraphOfGroups G).bassSerreToAut b₀ (φ.symm g) • x') = _
  rw [GraphOfGroups.bassSerreToAut_smul_vertex, GraphOfGroups.bassSerreProj_mapV_smul]

private theorem smul_eq_iff_bassSerreProj_eq (x y : (bassSerreGTree G).V) :
    (∃ g : CoprodI G, g • x = y) ↔
      ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV x =
        ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV y := by
  let T₀ := SerreGraph.spanningTreeOfIsTree (starSerreGraph_isTree ι)
  let b₀ : (starSerreGraph ι).V := none
  let φ := (T₀.π₁Equivπ₁Tree b₀ (starGraphOfGroups G)).trans (starπ₁TreeEquivCoprodI G)
  let x' : ((starGraphOfGroups G).bassSerreGTree b₀).V := x
  let y' : ((starGraphOfGroups G).bassSerreGTree b₀).V := y
  have hiff : (∃ g : CoprodI G, g • x = y) ↔
      ∃ γ : GraphOfGroups.π₁ (starGraphOfGroups G) b₀, γ • x' = y' := by
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨φ.symm g, hg⟩, fun ⟨γ, hγ⟩ ↦ ⟨φ γ, ?_⟩⟩
    change (φ.symm (φ γ)) • x' = y'
    rwa [φ.symm_apply_apply]
  exact hiff.trans ((starGraphOfGroups G).orbit_bassSerreGTree_vertex_eq_iff b₀ x' y')

private theorem bassSerreProj_mapV_eq_of_quotientHom_eq (H : _root_.Subgroup (CoprodI G))
    {x y : (bassSerreGTree G).V}
    (h : ((bassSerreGTree G).toSerreGraph.quotientHom H).mapV x =
      ((bassSerreGTree G).toSerreGraph.quotientHom H).mapV y) :
    ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV x =
      ((starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)).mapV y := by
  obtain ⟨k, hk⟩ := ((bassSerreGTree G).toSerreGraph.quotientHom_mapV_eq_iff H).mp h
  rw [← hk, _root_.Subgroup.smul_def]
  exact (bassSerreProj_mapV_smul G (k : CoprodI G) x).symm

/-- The reversal-closed star dart set `{πE (baseDart G i), rev (πE (baseDart G i)) | i : ι}` in
the quotient graph `(bassSerreGTree G).toSerreGraph.quotientGraph H`. -/
@[expose] def quotientStarDarts (H : _root_.Subgroup (CoprodI G)) :
    Set ((bassSerreGTree G).toSerreGraph.quotientGraph H).E :=
  {d | ∃ i : ι,
    d = ((bassSerreGTree G).toSerreGraph.quotientHom H).mapE (baseDart G i) ∨
    d = ((bassSerreGTree G).toSerreGraph.quotientGraph H).rev
      (((bassSerreGTree G).toSerreGraph.quotientHom H).mapE (baseDart G i))}

/-- Definitional unfolding of `Monoid.CoprodI.quotientStarDarts`. -/
theorem quotientStarDarts_def (H : _root_.Subgroup (CoprodI G)) :
    quotientStarDarts G H =
      {d | ∃ i : ι,
        d = ((bassSerreGTree G).toSerreGraph.quotientHom H).mapE (baseDart G i) ∨
        d = ((bassSerreGTree G).toSerreGraph.quotientGraph H).rev
          (((bassSerreGTree G).toSerreGraph.quotientHom H).mapE (baseDart G i))} := rfl

/-- `quotientStarDarts G H` is closed under dart reversal. -/
theorem rev_mem_quotientStarDarts (H : _root_.Subgroup (CoprodI G))
    (d : ((bassSerreGTree G).toSerreGraph.quotientGraph H).E)
    (hd : d ∈ quotientStarDarts G H) :
    ((bassSerreGTree G).toSerreGraph.quotientGraph H).rev d ∈ quotientStarDarts G H := by
  rcases hd with ⟨i, rfl | rfl⟩
  · exact ⟨i, Or.inr rfl⟩
  · rw [SerreGraph.rev_rev]; exact ⟨i, Or.inl rfl⟩

private theorem quotientHom_mapV_baseOuter_ne_baseCenter (H : _root_.Subgroup (CoprodI G)) (i : ι) :
    ((bassSerreGTree G).toSerreGraph.quotientHom H).mapV (baseOuter G i) ≠
      ((bassSerreGTree G).toSerreGraph.quotientHom H).mapV (baseCenter G) := fun heq ↦ by
  have hp := bassSerreProj_mapV_eq_of_quotientHom_eq G H heq
  rw [bassSerreProj_mapV_baseOuter, bassSerreProj_mapV_baseCenter] at hp
  exact Option.some_ne_none i hp

private theorem quotientHom_mapV_baseOuter_inj (H : _root_.Subgroup (CoprodI G)) {i j : ι}
    (heq : ((bassSerreGTree G).toSerreGraph.quotientHom H).mapV (baseOuter G i) =
      ((bassSerreGTree G).toSerreGraph.quotientHom H).mapV (baseOuter G j)) : i = j := by
  have hp := bassSerreProj_mapV_eq_of_quotientHom_eq G H heq
  rw [bassSerreProj_mapV_baseOuter, bassSerreProj_mapV_baseOuter] at hp
  exact Option.some.inj hp

private theorem quotientStar_reduced_two_step (H : _root_.Subgroup (CoprodI G))
    {a b c : ((bassSerreGTree G).toSerreGraph.quotientGraph H).V}
    (e : a ⟶ b) (f : b ⟶ c) (he : e.1 ∈ quotientStarDarts G H)
    (hf : f.1 ∈ quotientStarDarts G H)
    (hne : f.1 ≠ ((bassSerreGTree G).toSerreGraph.quotientGraph H).rev e.1) :
    b = ((bassSerreGTree G).toSerreGraph.quotientHom H).mapV (baseCenter G) ∧
      a ≠ c := by
  let Δ := (bassSerreGTree G).toSerreGraph.quotientGraph H
  let π := (bassSerreGTree G).toSerreGraph.quotientHom H
  have hsrc : ∀ i : ι, Δ.src (π.mapE (baseDart G i)) = π.mapV (baseCenter G) := fun i ↦ by
    rw [π.map_src]; exact congrArg π.mapV (bassSerreGTree_src_baseDart G i)
  have htgt : ∀ i : ι, Δ.tgt (π.mapE (baseDart G i)) = π.mapV (baseOuter G i) := fun i ↦ by
    rw [π.map_tgt]; exact congrArg π.mapV (bassSerreGTree_tgt_baseDart G i)
  rcases he with ⟨i, hi | hi⟩
  · exfalso
    have hb : b = π.mapV (baseOuter G i) := by rw [← e.2.2, hi, htgt i]
    rcases hf with ⟨j, hj | hj⟩
    · have hb' : b = π.mapV (baseCenter G) := by rw [← f.2.1, hj, hsrc j]
      exact quotientHom_mapV_baseOuter_ne_baseCenter G H i (hb.symm.trans hb')
    · have hb' : b = π.mapV (baseOuter G j) := by
        rw [← f.2.1, hj, Δ.src_rev, htgt j]
      obtain rfl := quotientHom_mapV_baseOuter_inj G H (hb.symm.trans hb')
      exact hne (hj.trans (congrArg Δ.rev hi.symm))
  · have ha : a = π.mapV (baseOuter G i) := by
      rw [← e.2.1, hi, Δ.src_rev, htgt i]
    have hb : b = π.mapV (baseCenter G) := by
      rw [← e.2.2, hi, Δ.tgt_rev, hsrc i]
    rcases hf with ⟨j, hj | hj⟩
    · have hc : c = π.mapV (baseOuter G j) := by rw [← f.2.2, hj, htgt j]
      refine ⟨hb, fun hac ↦ ?_⟩
      obtain rfl := quotientHom_mapV_baseOuter_inj G H (ha.symm.trans (hac.trans hc))
      exact hne (by rw [hj, hi, Δ.rev_rev])
    · exfalso
      have hb' : b = π.mapV (baseOuter G j) := by rw [← f.2.1, hj, Δ.src_rev, htgt j]
      exact (quotientHom_mapV_baseOuter_ne_baseCenter G H j (hb'.symm.trans hb)).elim

/-- The star dart set `quotientStarDarts G H` is acyclic in
`(bassSerreGTree G).toSerreGraph.quotientGraph H`. -/
theorem isAcyclic_restrict_quotientStarDarts (H : _root_.Subgroup (CoprodI G)) :
    (((bassSerreGTree G).toSerreGraph.quotientGraph H).restrict
      (quotientStarDarts G H) (rev_mem_quotientStarDarts G H)).IsAcyclic := by
  let Δ := (bassSerreGTree G).toSerreGraph.quotientGraph H
  let π := (bassSerreGTree G).toSerreGraph.quotientHom H
  rw [Δ.isAcyclic_restrict_iff]
  intro u p hp hpS
  rcases p with _ | @⟨b, _, q, f⟩
  · rfl
  exfalso
  have hfS : f.1 ∈ quotientStarDarts G H := hpS f.1 (by simp)
  rcases q with _ | @⟨c, _, r, e⟩
  · rcases hfS with ⟨i, hi | hi⟩
    · have hs : u = π.mapV (baseCenter G) := by
        rw [← f.2.1, hi, π.map_src]; exact congrArg π.mapV (bassSerreGTree_src_baseDart G i)
      have ht : u = π.mapV (baseOuter G i) := by
        rw [← f.2.2, hi, π.map_tgt]; exact congrArg π.mapV (bassSerreGTree_tgt_baseDart G i)
      exact quotientHom_mapV_baseOuter_ne_baseCenter G H i (ht.symm.trans hs)
    · have hs : u = π.mapV (baseOuter G i) := by
        rw [← f.2.1, hi, Δ.src_rev, π.map_tgt]
        exact congrArg π.mapV (bassSerreGTree_tgt_baseDart G i)
      have ht : u = π.mapV (baseCenter G) := by
        rw [← f.2.2, hi, Δ.tgt_rev, π.map_src]
        exact congrArg π.mapV (bassSerreGTree_src_baseDart G i)
      exact quotientHom_mapV_baseOuter_ne_baseCenter G H i (hs.symm.trans ht)
  · have h1 := (SerreGraph.Path.isReduced_cons_cons Δ r e f).mp hp
    have heS : e.1 ∈ quotientStarDarts G H := hpS e.1 (by simp)
    obtain ⟨hb, hcu⟩ := quotientStar_reduced_two_step G H e f heS hfS h1.2
    rcases r with _ | @⟨_, _, s, g⟩
    · exact hcu rfl
    · have hgS : g.1 ∈ quotientStarDarts G H := hpS g.1 (by simp)
      have h2 := (SerreGraph.Path.isReduced_cons_cons Δ s g e).mp h1.1
      have hc := (quotientStar_reduced_two_step G H g e hgS heS h2.2).1
      have hc_outer : ∃ i : ι, c = π.mapV (baseOuter G i) := by
        rcases heS with ⟨i, hi | hi⟩
        · exact False.elim (quotientHom_mapV_baseOuter_ne_baseCenter G H i
            (hb.symm.trans (by
              rw [← e.2.2, hi, π.map_tgt]
              exact congrArg π.mapV (bassSerreGTree_tgt_baseDart G i))).symm)
        · exact ⟨i, by
            rw [← e.2.1, hi, Δ.src_rev, π.map_tgt]
            exact congrArg π.mapV (bassSerreGTree_tgt_baseDart G i)⟩
      obtain ⟨i, hi⟩ := hc_outer
      exact quotientHom_mapV_baseOuter_ne_baseCenter G H i (hi.symm.trans hc)

/-- Every subgroup `H ≤ CoprodI G` admits a spanning tree `T_H` of
`(bassSerreGTree G).toSerreGraph.quotientGraph H` containing `quotientStarDarts G H` together with
a `QuotientLift L` such that `L.liftV (H • baseCenter G) = baseCenter G` and
`L.liftV (H • baseOuter G i) = baseOuter G i` for all `i : ι` simultaneously. -/
theorem exists_spanningTree_quotientLift_baseOuter (H : _root_.Subgroup (CoprodI G)) :
    ∃ (T_H : ((bassSerreGTree G).toSerreGraph.quotientGraph H).SpanningTree)
      (L : SerreGraph.QuotientLift (bassSerreGTree G).toSerreGraph H T_H),
      L.liftV (((bassSerreGTree G).toSerreGraph.quotientHom H).mapV (baseCenter G)) =
        baseCenter G ∧
      ∀ i : ι,
        L.liftV (((bassSerreGTree G).toSerreGraph.quotientHom H).mapV (baseOuter G i)) =
          baseOuter G i := by
  let Γ := (bassSerreGTree G).toSerreGraph
  let Δ := Γ.quotientGraph H
  let π := Γ.quotientHom H
  obtain ⟨T_H, hSub⟩ := Δ.exists_spanningTree_superset
    (Γ.quotientGraph_connected H (bassSerreGTree G).isTree.connected)
    (quotientStarDarts G H) (rev_mem_quotientStarDarts G H)
    (isAcyclic_restrict_quotientStarDarts G H)
  obtain ⟨L₀⟩ := SerreGraph.exists_quotientLift Γ H T_H
  obtain ⟨h₀, hh₀⟩ := (Γ.quotientHom_mapV_eq_iff H).mp
    (L₀.mapV_liftV (π.mapV (baseCenter G)))
  let L : SerreGraph.QuotientLift Γ H T_H :=
    { liftV := fun v ↦ h₀ • L₀.liftV v
      liftDart := fun d ↦ h₀ • L₀.liftDart d
      γ := fun d ↦ h₀ * L₀.γ d * h₀⁻¹
      mapV_liftV := fun v ↦ by rw [SerreGraph.quotientHom_mapV_smul, L₀.mapV_liftV]
      mapE_liftDart := fun d ↦ by rw [SerreGraph.quotientHom_mapE_smul, L₀.mapE_liftDart]
      liftDart_rev := fun d ↦ by rw [L₀.liftDart_rev, SerreGraph.IsGraphAction.rev_smul]
      tgt_liftDart := fun d ↦ by
        rw [SerreGraph.IsGraphAction.tgt_smul, L₀.tgt_liftDart, ← mul_smul, ← mul_smul]
        congr 1; group
      γ_eq_one_of_mem := fun d hd ↦ by rw [L₀.γ_eq_one_of_mem d hd, mul_one, mul_inv_cancel] }
  refine ⟨T_H, L, hh₀, fun i ↦ ?_⟩
  let d : Δ.E := π.mapE (baseDart G i)
  have hd : d ∈ T_H.darts := hSub ⟨i, Or.inl rfl⟩
  obtain ⟨hᵢ, hhᵢ⟩ := (Γ.quotientHom_mapE_eq_iff H).mp (L.mapE_liftDart d)
  have hsrc : (hᵢ : CoprodI G) • baseCenter G = baseCenter G := by
    have hs1 : Γ.src (hᵢ • L.liftDart d) = Γ.src (baseDart G i) := congrArg Γ.src hhᵢ
    rw [SerreGraph.IsGraphAction.src_smul, L.src_liftDart_of_mem hd, bassSerreGTree_src_baseDart]
      at hs1
    have hd_src : Δ.src d = π.mapV (baseCenter G) := by
      dsimp only [d]; rw [π.map_src, bassSerreGTree_src_baseDart]
    rw [hd_src] at hs1
    have hL_center : L.liftV (π.mapV (baseCenter G)) = baseCenter G := by
      dsimp only [L]; exact hh₀
    rw [hL_center] at hs1
    rwa [← _root_.Subgroup.smul_def]
  have hhᵢ_one : hᵢ = 1 := Subtype.ext <| _root_.Subgroup.mem_bot.mp <|
    (stabilizer_baseCenter G) ▸ (hsrc : (hᵢ : CoprodI G) ∈ MulAction.stabilizer _ _)
  have hdart_eq : L.liftDart d = baseDart G i := by
    rw [← one_smul H (L.liftDart d), ← hhᵢ_one, hhᵢ]
  have htgt : Γ.tgt (L.liftDart d) = Γ.tgt (baseDart G i) := congrArg Γ.tgt hdart_eq
  rw [L.tgt_liftDart_of_mem hd, bassSerreGTree_tgt_baseDart] at htgt
  have hd_tgt : Δ.tgt d = π.mapV (baseOuter G i) := by
    dsimp only [d]; rw [π.map_tgt, bassSerreGTree_tgt_baseDart]
  rwa [← hd_tgt]

private noncomputable def equivSubtypeOfSubsingleton {J : Type*} (M : J → Type*)
    [∀ j, Group (M j)] (P : J → Prop) (hsub : ∀ j, ¬ P j → Subsingleton (M j)) :
    CoprodI M ≃* CoprodI (fun s : {j : J // P j} ↦ M s.1) := by
  classical
  let f : ∀ j, M j →* CoprodI (fun s : {j : J // P j} ↦ M s.1) := fun j ↦
    if hj : P j then CoprodI.of (M := fun s : {j : J // P j} ↦ M s.1) (i := ⟨j, hj⟩) else 1
  exact MonoidHom.toMulEquiv (CoprodI.lift f)
    (CoprodI.lift fun s ↦ CoprodI.of (M := M) (i := s.1))
    (CoprodI.ext_hom _ _ fun j ↦ MonoidHom.ext fun x ↦ by
      by_cases hj : P j
      · simp [f, hj]
      · have := hsub j hj
        rw [Subsingleton.elim x 1, map_one, map_one])
    (CoprodI.ext_hom _ _ fun s ↦ MonoidHom.ext fun _ ↦ by simp [f, s.2])

private theorem equivSubtypeOfSubsingleton_symm_apply_of {J : Type*} (M : J → Type*)
    [∀ j, Group (M j)] (P : J → Prop) (hsub : ∀ j, ¬ P j → Subsingleton (M j))
    (s : {j : J // P j}) (x : M s.1) :
    (equivSubtypeOfSubsingleton M P hsub).symm
        (CoprodI.of (M := fun t : {j : J // P j} ↦ M t.1) (i := s) x) =
      CoprodI.of (M := M) (i := s.1) x :=
  CoprodI.lift_of ..

private noncomputable def optionNeEquiv (α : Type*) : α ≃ {j : Option α // j ≠ none} where
  toFun a := ⟨some a, Option.some_ne_none a⟩
  invFun j := Option.get j.1 (Option.isSome_iff_ne_none.mpr j.2)
  left_inv _ := rfl
  right_inv j := Subtype.ext (by
    rcases hj : j.1 with _ | a
    · exact False.elim (j.2 hj)
    · simp [hj])

private noncomputable def optionRightEquiv {α : Type*} (M : Option α → Type*)
    [∀ o, Group (M o)] :
    CoprodI (fun j : {j : Option α // j ≠ none} ↦ M j.1) ≃*
      CoprodI (fun a : α ↦ M (some a)) :=
  (mapMulEquivOfEquiv (optionNeEquiv α) (fun j ↦ M j.1)).symm

private noncomputable def equivOptionElim {α : Type*} {M : Option α → Type*}
    [∀ o, Group (M o)] :
    CoprodI M ≃* _root_.Monoid.Coprod (M none) (CoprodI (fun a : α ↦ M (some a))) :=
  (coprodEquivSingleErase (none : Option α)).trans
    (MulEquiv.coprodCongr (MulEquiv.refl _) (optionRightEquiv M))

private theorem equivOptionElim_symm_inl {α : Type*} {M : Option α → Type*} [∀ o, Group (M o)]
    (x : M none) :
    (equivOptionElim (M := M)).symm (_root_.Monoid.Coprod.inl x) =
      CoprodI.of (M := M) (i := none) x := by
  apply (equivOptionElim (M := M)).injective
  simp [equivOptionElim]

private theorem equivOptionElim_symm_inr_of {α : Type*} {M : Option α → Type*} [∀ o, Group (M o)]
    (a : α) (x : M (some a)) :
    (equivOptionElim (M := M)).symm (_root_.Monoid.Coprod.inr (CoprodI.of (i := a) x)) =
      CoprodI.of (M := M) (i := some a) x := by
  apply (equivOptionElim (M := M)).injective
  rw [MulEquiv.apply_symm_apply]
  dsimp only [equivOptionElim]
  rw [MulEquiv.trans_apply, coprodEquivSingleErase_apply_of_ne (Option.some_ne_none a),
    MulEquiv.coprodCongr_apply, _root_.Monoid.Coprod.map_apply_inr]
  exact congrArg _root_.Monoid.Coprod.inr
    (mapMulEquivOfEquiv_symm_apply_of (optionNeEquiv α) (fun j ↦ M j.1) x).symm

private theorem isInternal_kurosh_doubleCoset_of_data {ι : Type*} {H : Type*} [Group H]
    {V₀ W : Type*} [Group W] (Stab : V₀ → _root_.Subgroup H) (F : _root_.Subgroup H) (eF : W ≃* F)
    (eOuterK : _root_.Monoid.Coprod (CoprodI fun t : V₀ ↦ ↥(Stab t)) W ≃* H)
    (hF_coe : ∀ w : W, (eF w : H) = eOuterK (_root_.Monoid.Coprod.inr w))
    (heOuterK_inl : ∀ (t : V₀) (k : Stab t), eOuterK (_root_.Monoid.Coprod.inl (of (i :=
      t) k)) = k.1)
    (DC : ι → Type*) (eIdx : (Σ i, DC i) ≃ V₀) (B : ∀ i : ι, DC i → _root_.Subgroup H)
    (hB_eq : ∀ p : Σ i, DC i, B p.1 p.2 = Stab (eIdx p)) :
    IsInternal (fun o : Option (Σ i, DC i) ↦ Option.elim o F (fun p ↦ B p.1 p.2)) := by
  let eB : (CoprodI fun p : Σ i, DC i ↦ ↥(B p.1 p.2)) ≃* (CoprodI fun t : V₀ ↦ ↥(Stab t)) :=
    (MulEquiv.coprodICongr fun p ↦ MulEquiv.subgroupCongr (hB_eq p)).trans
      (mapMulEquivOfEquiv eIdx (fun t : V₀ ↦ ↥(Stab t)))
  let fam : Option (Σ i, DC i) → Type _ := fun o ↦ ↥(Option.elim o F (fun p ↦ B p.1 p.2))
  let eAll : CoprodI fam ≃* H :=
    (equivOptionElim (M := fam)).trans <|
      (MulEquiv.coprodCongr eF.symm eB).trans <|
        (MulEquiv.coprodComm _ _).trans eOuterK
  have heAll_apply : ∀ z : CoprodI fam,
      eAll z = eOuterK (MulEquiv.coprodComm _ _ (MulEquiv.coprodCongr eF.symm eB
        (equivOptionElim (M := fam) z))) := fun _ ↦ rfl
  refine IsInternal.of_mulEquiv eAll ?_
  rintro (_ | p) x
  · let x' : F := x
    have hx : (equivOptionElim (M := fam)) (of (M := fam) (i := none) x) =
        (_root_.Monoid.Coprod.inl x' : _root_.Monoid.Coprod ↥F (CoprodI fun q : Σ i,
          DC i ↦ ↥(B q.1 q.2))) := by
      rw [← equivOptionElim_symm_inl, MulEquiv.apply_symm_apply]; rfl
    have h1 : (MulEquiv.coprodCongr eF.symm eB)
          (equivOptionElim (M := fam) (of (M := fam) (i := none) x)) =
        _root_.Monoid.Coprod.inl (eF.symm x') := by
      rw [hx, MulEquiv.coprodCongr_apply, _root_.Monoid.Coprod.map_apply_inl]; rfl
    rw [heAll_apply, h1, MulEquiv.coprodComm_apply, _root_.Monoid.Coprod.swap_inl, ← hF_coe]
    exact congrArg Subtype.val (eF.apply_symm_apply x')
  · let x' : B p.1 p.2 := x
    have hx : (equivOptionElim (M := fam)) (of (M := fam) (i := some p) x) =
        (_root_.Monoid.Coprod.inr (of (i := p) x') :
          _root_.Monoid.Coprod ↥F (CoprodI fun q : Σ i, DC i ↦ ↥(B q.1 q.2))) := by
      rw [← equivOptionElim_symm_inr_of, MulEquiv.apply_symm_apply]; rfl
    have h1 : (MulEquiv.coprodCongr eF.symm eB)
          (equivOptionElim (M := fam) (of (M := fam) (i := some p) x)) =
        _root_.Monoid.Coprod.inr (eB (of (i := p) x')) := by
      rw [hx, MulEquiv.coprodCongr_apply, _root_.Monoid.Coprod.map_apply_inr]; rfl
    have heB : eB (of (i := p) x') =
        of (M := fun t : V₀ ↦ ↥(Stab t)) (i := eIdx p)
          ((MulEquiv.subgroupCongr (hB_eq p)) x') := by
      dsimp only [eB]
      rw [MulEquiv.trans_apply, MulEquiv.coprodICongr_apply_of]
      exact mapMulEquivOfEquiv_apply_of eIdx (fun t : V₀ ↦ ↥(Stab t))
        ((MulEquiv.subgroupCongr (hB_eq p)) x')
    rw [heAll_apply, h1, MulEquiv.coprodComm_apply, _root_.Monoid.Coprod.swap_inr, heB,
      heOuterK_inl]
    exact MulEquiv.subgroupCongr_apply (hB_eq p) x'

private theorem isInternal_sigma_split {ι : Type u} {H : Type (max u w)} [Group H]
    (F : _root_.Subgroup H) (DC : ι → Type (max u w)) (B : ∀ i : ι, DC i → _root_.Subgroup H)
    (hInt : IsInternal (fun o : Option (Σ i, DC i) ↦ Option.elim o F (fun p ↦ B p.1 p.2))) :
    let A : ι → _root_.Subgroup H := fun i ↦ ⨆ D, B i D
    IsInternal (fun o : Option ι ↦ Option.elim o F A) ∧
      ∀ i, IsInternal (fun D ↦ (B i D).subgroupOf (A i)) := by
  let J : Option ι → Type (max u w) := Option.rec PUnit.{max u w + 1} DC
  let B' : (o : Option ι) → J o → _root_.Subgroup H := fun
    | none, _ => F
    | some i, D => B i D
  let famAll : Option (Σ i, DC i) → _root_.Subgroup H := (Option.elim · F (fun p ↦ B p.1 p.2))
  let eSigma : (Σ o : Option ι, J o) ≃ Option (Σ i, DC i) :=
    { toFun := fun
        | ⟨none, _⟩ => none
        | ⟨some i, D⟩ => some ⟨i, D⟩
      invFun := fun
        | none => ⟨none, PUnit.unit⟩
        | some p => ⟨some p.1, p.2⟩
      left_inv := fun
        | ⟨none, PUnit.unit⟩ => rfl
        | ⟨some _, _⟩ => rfl
      right_inv := fun
        | none => rfl
        | some _ => rfl }
  have hfam : ∀ q : Σ o : Option ι, J o, B' q.1 q.2 = famAll (eSigma q) := fun
    | ⟨none, _⟩ => rfl
    | ⟨some _, _⟩ => rfl
  have hIntSigma : IsInternal (fun q : Σ o : Option ι, J o ↦ B' q.1 q.2) := by
    refine IsInternal.of_mulEquiv_congr
      ((mapMulEquivOfEquiv eSigma (fun o ↦ ↥(famAll o))).trans hInt.mulEquiv)
      (fun q ↦ MulEquiv.subgroupCongr (hfam q).symm)
      fun q x ↦ ?_
    rw [MulEquiv.trans_apply, mapMulEquivOfEquiv_apply_of, IsInternal.mulEquiv_apply_of]
    cases q with | mk o d => exact (MulEquiv.subgroupCongr_apply (hfam ⟨o, d⟩).symm x).symm
  refine ⟨?_, fun i ↦ hIntSigma.sigma_factor (some i)⟩
  have heq : (fun o : Option ι ↦ ⨆ d : J o, B' o d) =
      (fun o : Option ι ↦ Option.elim o F (fun i ↦ ⨆ D, B i D)) := by
    funext o
    cases o with
    | none => exact iSup_const
    | some i => rfl
  exact heq ▸ hIntSigma.sigma_outer

/-- **Bass–Serre Double-Coset Kurosh Decomposition**: for every `H ≤ CoprodI G`, there exist a free
subgroup `F ≤ H` and double-coset representatives `s i : H \ CoprodI G / (of (i := i)).range →
CoprodI G` with `s i (DoubleCoset.mk H (of (i := i)).range 1) = 1` simultaneously for all `i : ι`
such that `H` decomposes internally over `F` and `B i D = (H ⊓ MulAut.conj (s i D) •
(of (i := i)).range).subgroupOf H` (and hence also over `F` and `A i = ⨆ D, B i D`, with each
`A i` decomposing internally over `D ↦ (B i D).subgroupOf (A i)`). -/
theorem exists_internal_kurosh_doubleCoset (H : _root_.Subgroup (CoprodI G)) :
    ∃ (F : _root_.Subgroup H)
      (s : ∀ i : ι,
        DoubleCoset.Quotient (H : Set (CoprodI G)) (of (M := G) (i := i)).range → CoprodI G),
      IsFreeGroup F ∧
      (∀ i D, DoubleCoset.mk H (of (M := G) (i := i)).range (s i D) = D) ∧
      (∀ i, s i (DoubleCoset.mk H (of (M := G) (i := i)).range 1) = 1) ∧
      let B : ∀ i : ι,
          DoubleCoset.Quotient (H : Set (CoprodI G))
          (of (M := G) (i := i)).range → _root_.Subgroup H :=
        fun i D ↦ (H ⊓ MulAut.conj (s i D) • (of (M := G) (i := i)).range).subgroupOf H
      let A : ι → _root_.Subgroup H := fun i ↦ ⨆ D, B i D
      IsInternal (fun o : Option (Σ i,
          DoubleCoset.Quotient (H : Set (CoprodI G)) (of (M := G) (i := i)).range) ↦
        Option.elim o F (fun p ↦ B p.1 p.2)) ∧
      IsInternal (fun o : Option ι ↦ Option.elim o F A) ∧
      ∀ i, IsInternal (fun D ↦ (B i D).subgroupOf (A i)) := by
  classical
  let T := bassSerreGTree G
  let Γ := T.toSerreGraph
  let Δ := Γ.quotientGraph H
  let π := Γ.quotientHom H
  let proj := (starGraphOfGroups G).bassSerreProj (none : (starSerreGraph ι).V)
  obtain ⟨T_H, L, _, hL_outer⟩ := exists_spanningTree_quotientLift_baseOuter G H
  obtain ⟨O_H, hO_H⟩ := SerreGraph.exists_isOrientation Δ
  let eK := T.kuroshSubgroupEquiv (stabilizer_bassSerreGTree_dart G) H hO_H L
  let P : Δ.V → Prop := fun v ↦ proj.mapV (L.liftV v) ≠ none
  have hsub : ∀ v, ¬ P v → Subsingleton ↥(MulAction.stabilizer H (L.liftV v)) := fun v hv ↦
    ⟨fun a b ↦ Subtype.ext <| Subtype.ext <| by
      have hbot := stabilizer_bassSerreGTree_vertex_of_mapV_eq_none G (Classical.not_not.mp hv)
      have ha : (a.1 : CoprodI G) ∈ MulAction.stabilizer (CoprodI G) (L.liftV v) := a.2
      have hb : (b.1 : CoprodI G) ∈ MulAction.stabilizer (CoprodI G) (L.liftV v) := b.2
      rw [hbot, _root_.Subgroup.mem_bot] at ha hb
      exact ha.trans hb.symm⟩
  let eSub := equivSubtypeOfSubsingleton (fun v : Δ.V ↦ ↥(MulAction.stabilizer H (L.liftV v)))
    P hsub
  let eOuterK : _root_.Monoid.Coprod
      (CoprodI fun t : {v : Δ.V // P v} ↦ ↥(MulAction.stabilizer H (L.liftV t.1)))
      (FreeGroup ↥(O_H \ T_H.darts)) ≃* H :=
    (MulEquiv.coprodCongr eSub.symm (MulEquiv.refl _)).trans eK.symm
  let φF : FreeGroup ↥(O_H \ T_H.darts) →* H :=
    eOuterK.toMonoidHom.comp _root_.Monoid.Coprod.inr
  have hφF_inj : Function.Injective φF := eOuterK.injective.comp _root_.Monoid.Coprod.inr_injective
  let F : _root_.Subgroup H := φF.range
  let eF : FreeGroup ↥(O_H \ T_H.darts) ≃* F := MonoidHom.ofInjective hφF_inj
  have hF_free : IsFreeGroup F := (FreeGroupBasis.ofRepr eF.symm).isFreeGroup
  let DC (i : ι) := DoubleCoset.Quotient (H : Set (CoprodI G)) (of (M := G) (i := i)).range
  let vOfDC : (Σ i : ι, DC i) → Δ.V := fun p ↦
    Quotient.liftOn' p.2 (fun g ↦ π.mapV (g • baseOuter G p.1)) fun g₁ g₂ hrel ↦ by
      obtain ⟨h, hh, k, ⟨a, rfl⟩, hEq⟩ := DoubleCoset.eq.mp (Quotient.sound hrel)
      have hk_stab : of (M := G) (i := p.1) a ∈
          MulAction.stabilizer (CoprodI G) (baseOuter G p.1) :=
        (stabilizer_baseOuter G p.1).symm ▸ ⟨a, rfl⟩
      rw [hEq, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp hk_stab]
      exact (Γ.quotientHom_mapV_eq_iff H).mpr ⟨⟨h, hh⟩, rfl⟩
  have hvOfDC_mk : ∀ (i : ι) (g : CoprodI G),
      vOfDC ⟨i, DoubleCoset.mk H (of (M := G) (i := i)).range g⟩ = π.mapV (g • baseOuter G i) :=
    fun _ _ ↦ rfl
  have hvOfDC_proj : ∀ p : Σ i, DC i, proj.mapV (L.liftV (vOfDC p)) = some p.1 := fun ⟨i, D⟩ ↦ by
    induction D using Quotient.inductionOn' with | h g =>
    rw [hvOfDC_mk]
    have hp := bassSerreProj_mapV_eq_of_quotientHom_eq G H
      (L.mapV_liftV (π.mapV (g • baseOuter G i)))
    rw [hp, bassSerreProj_mapV_smul, bassSerreProj_mapV_baseOuter]
  have hvOfDC_P : ∀ p : Σ i, DC i, P (vOfDC p) := fun p ↦ by
    rw [show P (vOfDC p) ↔ proj.mapV (L.liftV (vOfDC p)) ≠ none from Iff.rfl, hvOfDC_proj p]
    exact Option.some_ne_none p.1
  have hvOfDC_bij :
      Function.Bijective (fun p : Σ i, DC i ↦ (⟨vOfDC p, hvOfDC_P p⟩ : {v : Δ.V // P v})) := by
    refine ⟨fun ⟨i₁, D₁⟩ ⟨i₂, D₂⟩ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · have hv_eq : vOfDC ⟨i₁, D₁⟩ = vOfDC ⟨i₂, D₂⟩ := congrArg Subtype.val h
      have hi : i₁ = i₂ := Option.some.inj <|
        (hvOfDC_proj ⟨i₁, D₁⟩).symm.trans ((congrArg (fun x ↦ proj.mapV (L.liftV x)) hv_eq).trans
          (hvOfDC_proj ⟨i₂, D₂⟩))
      subst hi
      induction D₁ using Quotient.inductionOn' with | h g₁ =>
      induction D₂ using Quotient.inductionOn' with | h g₂ =>
      rw [hvOfDC_mk, hvOfDC_mk, Γ.quotientHom_mapV_eq_iff H] at hv_eq
      obtain ⟨k, hk⟩ := hv_eq
      rw [_root_.Subgroup.smul_def] at hk
      have hstab : (g₁⁻¹ * (k : CoprodI G)⁻¹ * g₂) • baseOuter G i₁ = baseOuter G i₁ := by
        rw [mul_smul, mul_smul, ← hk, inv_smul_smul, inv_smul_smul]
      have hmem : g₁⁻¹ * (k : CoprodI G)⁻¹ * g₂ ∈ (of (M := G) (i := i₁)).range :=
        (stabilizer_baseOuter G i₁) ▸ (hstab : _ ∈ MulAction.stabilizer (CoprodI G) _)
      refine congrArg (Sigma.mk i₁) (DoubleCoset.eq.mpr ⟨(k : CoprodI G), k.2,
        g₁⁻¹ * (k : CoprodI G)⁻¹ * g₂, hmem, by group⟩)
    · cases hm : proj.mapV (L.liftV v) with
      | none => exact False.elim (hv hm)
      | some i =>
        have hproj : proj.mapV (baseOuter G i) = proj.mapV (L.liftV v) := by
          rw [bassSerreProj_mapV_baseOuter, hm]
        obtain ⟨g, hg⟩ := (smul_eq_iff_bassSerreProj_eq G (baseOuter G i) (L.liftV v)).mpr hproj
        refine ⟨⟨i, DoubleCoset.mk H (of (M := G) (i := i)).range g⟩, Subtype.ext ?_⟩
        change vOfDC ⟨i, DoubleCoset.mk H (of (M := G) (i := i)).range g⟩ = v
        rw [hvOfDC_mk, hg, L.mapV_liftV]
  let eIdx : (Σ i, DC i) ≃ {v : Δ.V // P v} := Equiv.ofBijective _ hvOfDC_bij
  have hs_ex : ∀ (i : ι) (D : DC i), ∃ g : CoprodI G, g • baseOuter G i = L.liftV (vOfDC ⟨i, D⟩) :=
    fun i D ↦ (smul_eq_iff_bassSerreProj_eq G (baseOuter G i) (L.liftV (vOfDC ⟨i, D⟩))).mpr
      (by rw [bassSerreProj_mapV_baseOuter, hvOfDC_proj ⟨i, D⟩])
  let s : ∀ i : ι, DC i → CoprodI G := fun i D ↦
    if D = DoubleCoset.mk H (of (M := G) (i := i)).range 1 then 1 else (hs_ex i D).choose
  have hs_one : ∀ i, s i (DoubleCoset.mk H (of (M := G) (i := i)).range 1) = 1 := fun i ↦ by
    dsimp only [s]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hs_smul : ∀ i D, s i D • baseOuter G i = L.liftV (vOfDC ⟨i, D⟩) := fun i D ↦ by
    dsimp only [s]
    split_ifs with hD
    · subst hD
      rw [one_smul, hvOfDC_mk, one_smul]
      exact (hL_outer i).symm
    · exact (hs_ex i D).choose_spec
  have hs_dc : ∀ i D, DoubleCoset.mk H (of (M := G) (i := i)).range (s i D) = D := fun i D ↦ by
    have hpi : π.mapV (s i D • baseOuter G i) = π.mapV (D.out • baseOuter G i) := by
      rw [hs_smul i D, L.mapV_liftV]
      conv_rhs => rw [← hvOfDC_mk i D.out, DoubleCoset.out_eq']
    obtain ⟨h, hh⟩ := (Γ.quotientHom_mapV_eq_iff H).mp hpi
    rw [_root_.Subgroup.smul_def] at hh
    have hstab : (D.out⁻¹ * (h : CoprodI G) * s i D) • baseOuter G i = baseOuter G i := by
      rw [mul_smul, mul_smul, hh, inv_smul_smul]
    have hmem : D.out⁻¹ * (h : CoprodI G) * s i D ∈ (of (M := G) (i := i)).range :=
      (_root_.Subgroup.ext_iff.mp (stabilizer_baseOuter G i) _).mp hstab
    refine Eq.trans ?_ (DoubleCoset.out_eq' D)
    exact (DoubleCoset.eq.mpr ⟨(h : CoprodI G)⁻¹, H.inv_mem h.2, D.out⁻¹ * (h : CoprodI G) * s i D,
      hmem, by group⟩).symm
  let B : ∀ i : ι, DC i → _root_.Subgroup H := fun i D ↦
    (H ⊓ MulAut.conj (s i D) • (of (M := G) (i := i)).range).subgroupOf H
  have hB_eq : ∀ p : Σ i, DC i, B p.1 p.2 = MulAction.stabilizer H (L.liftV (eIdx p).1) :=
    fun ⟨i, D⟩ ↦ by
      apply _root_.Subgroup.map_injective H.subtype_injective
      rw [_root_.Subgroup.subgroupOf_map_subtype, T.map_stabilizer_subgroup_vertex H (L.liftV _),
        inf_comm _ H, ← inf_assoc, inf_idem]
      change H ⊓ MulAut.conj (s i D) • (of (M := G) (i := i)).range =
        H ⊓ MulAction.stabilizer (CoprodI G) (L.liftV (vOfDC ⟨i, D⟩))
      rw [← hs_smul i D, MulAction.stabilizer_smul_eq_stabilizer_map_conj,
        stabilizer_baseOuter]
      rfl
  have heOuterK_inl : ∀ (t : {v : Δ.V // P v}) (k : MulAction.stabilizer H (L.liftV t.1)),
      eOuterK (_root_.Monoid.Coprod.inl (of (i := t) k)) = k.1 := fun t k ↦ by
    change eK.symm (_root_.Monoid.Coprod.inl (eSub.symm (of (i := t) k))) = k.1
    rw [equivSubtypeOfSubsingleton_symm_apply_of]
    exact T.kuroshSubgroupEquiv_symm_inl_of (stabilizer_bassSerreGTree_dart G) H hO_H L t.1 k
  have hInt1 : IsInternal (fun o : Option (Σ i, DC i) ↦ Option.elim o F (fun p ↦ B p.1 p.2)) :=
    isInternal_kurosh_doubleCoset_of_data (fun t : {v : Δ.V // P v} ↦
        MulAction.stabilizer H (L.liftV t.1))
      F eF eOuterK (fun _ ↦ rfl) heOuterK_inl DC eIdx B hB_eq
  obtain ⟨hIntOuter, hIntInner⟩ := isInternal_sigma_split F DC B hInt1
  exact ⟨F, s, hF_free, hs_dc, hs_one, hInt1, hIntOuter, hIntInner⟩

end StarBassSerreKurosh

end Monoid.CoprodI

namespace Subgroup

section FactorIntersectionFreeFactor

open _root_.Monoid (CoprodI)
open _root_.Monoid.CoprodI
open PaperLib.Monoid.CoprodI

/-- **Kurosh Factor-Intersection Free Factor Theorem**: for every subgroup `H ≤ CoprodI G` and
every index `i₀ : ι`, `(H ⊓ (of (M := G) (i := i₀)).range).subgroupOf H` is a free factor of `H`
in a binary internal free product `Monoid.Coprod.IsInternal`. -/
theorem exists_isInternal_inf_of_range {ι : Type u} {G : ι → Type w} [∀ i, Group (G i)]
    (H : _root_.Subgroup (CoprodI G)) (i₀ : ι) :
    ∃ K : _root_.Subgroup H,
      Monoid.Coprod.IsInternal ((H ⊓
      (_root_.Monoid.CoprodI.of (M := G) (i := i₀)).range).subgroupOf H)
        K := by
  obtain ⟨F, s, _, _, hs_one, hInt, _, _⟩ :=
    PaperLib.Monoid.CoprodI.exists_internal_kurosh_doubleCoset G H
  let p₀ : Σ i : ι, DoubleCoset.Quotient (H : Set (CoprodI G)) (of (M := G) (i := i)).range :=
    ⟨i₀, DoubleCoset.mk H (of (M := G) (i := i₀)).range 1⟩
  let o₀ : Option (Σ i : ι,
      DoubleCoset.Quotient (H : Set (CoprodI G)) (of (M := G) (i := i)).range) :=
    some p₀
  have hsplit := hInt.splitSingle o₀
  have hB₀ : Option.elim o₀ F (fun p ↦
      (H ⊓ MulAut.conj (s p.1 p.2) • (of (M := G) (i := p.1)).range).subgroupOf H) =
      (H ⊓ (of (M := G) (i := i₀)).range).subgroupOf H := by
    change (H ⊓ MulAut.conj (s i₀ (DoubleCoset.mk H _ 1)) •
      (of (M := G) (i := i₀)).range).subgroupOf H = _
    rw [hs_one i₀, map_one, one_smul]
  rw [hB₀] at hsplit
  exact ⟨_, hsplit⟩

/-- Uniqueness up to group isomorphism of any complementary free factor `K ≤ H` to
`(H ⊓ (of (M := G) (i := i₀)).range).subgroupOf H`. -/
theorem nonempty_mulEquiv_of_isInternal_inf_of_range {ι : Type u} {G : ι → Type w}
    [∀ i, Group (G i)] {H : _root_.Subgroup (CoprodI G)} {i₀ : ι} {K₁ K₂ : _root_.Subgroup H}
    (h₁ : Monoid.Coprod.IsInternal
      ((H ⊓ (_root_.Monoid.CoprodI.of (M := G) (i := i₀)).range).subgroupOf H) K₁)
    (h₂ : Monoid.Coprod.IsInternal
      ((H ⊓ (_root_.Monoid.CoprodI.of (M := G) (i := i₀)).range).subgroupOf H) K₂) :
    Nonempty (K₁ ≃* K₂) :=
  ⟨h₁.mulEquivRightOfIsInternal h₂⟩

end FactorIntersectionFreeFactor

/-! ### 4. Active `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

open _root_.Monoid (CoprodI)
open _root_.Monoid.CoprodI
open PaperLib.Monoid.CoprodI

/-- Positive `[Nontrivial]` witness on `CoprodI (fun _ : Bool ↦ Multiplicative ℤ)` with
`H = Subgroup.normalClosure {of (i := true) (Multiplicative.ofAdd 2)}`: `H` admits a factor
right-coset system `R` with `H.doubleRep true R hR (DoubleCoset.mk H _ 1) = 1`, and
`H₀ := (H ⊓ (of (i := true)).range).subgroupOf H` splits off a nontrivial complementary free factor
`K ≤ H`. -/
private theorem exists_factorCosetRep_and_isInternal_bool_int_witness :
    let fam : Bool → Type := fun _ ↦ Multiplicative ℤ
    let H : _root_.Subgroup (CoprodI fam) :=
      _root_.Subgroup.normalClosure {of (M := fam) (i := true) (Multiplicative.ofAdd (2 : ℤ))}
    let H₀ : _root_.Subgroup H := (H ⊓ (of (M := fam) (i := true)).range).subgroupOf H
    (∃ (R : Quotient (QuotientGroup.rightRel H) → CoprodI fam)
      (hR : IsFactorCosetRep H true R),
      doubleRep H true R hR (DoubleCoset.mk H (of (M := fam) (i := true)).range 1) = 1) ∧
    ∃ K : _root_.Subgroup H, Monoid.Coprod.IsInternal H₀ K ∧ Nontrivial H₀ ∧ Nontrivial K := by
  let fam : Bool → Type := fun _ ↦ Multiplicative ℤ
  let x₂ : CoprodI fam := of (M := fam) (i := true) (Multiplicative.ofAdd (2 : ℤ))
  let H : _root_.Subgroup (CoprodI fam) := _root_.Subgroup.normalClosure {x₂}
  let H₀ : _root_.Subgroup H := (H ⊓ (of (M := fam) (i := true)).range).subgroupOf H
  obtain ⟨R, hR⟩ := exists_isFactorCosetRep H true
  obtain ⟨K, hInt⟩ := exists_isInternal_inf_of_range H true
  have hx₂_H : x₂ ∈ H := _root_.Subgroup.subset_normalClosure rfl
  have hx₂_range : x₂ ∈ (of (M := fam) (i := true)).range := ⟨Multiplicative.ofAdd (2 : ℤ), rfl⟩
  have hx₂_H₀ : (⟨x₂, hx₂_H⟩ : H) ∈ H₀ := ⟨hx₂_H, hx₂_range⟩
  have hx₂_ne : x₂ ≠ 1 := fun h ↦ by
    have hp := congrArg (singleProj (G := fam) true) h
    rw [singleProj_of_self, map_one] at hp
    exact (by decide : (Multiplicative.ofAdd (2 : ℤ) : Multiplicative ℤ) ≠ 1) hp
  have hntH₀ : Nontrivial H₀ :=
    ⟨⟨⟨⟨x₂, hx₂_H⟩, hx₂_H₀⟩, 1, fun h ↦ hx₂_ne (congrArg (fun z : H₀ ↦ (z.1 : CoprodI fam)) h)⟩⟩
  let a : CoprodI fam := of (M := fam) (i := false) (Multiplicative.ofAdd (1 : ℤ))
  let y : CoprodI fam := a * x₂ * a⁻¹
  have hy_H : y ∈ H := _root_.Subgroup.normalClosure_normal.conj_mem x₂ hx₂_H a
  have hy_not_range : y ∉ (of (M := fam) (i := true)).range := by
    rintro ⟨g, hg⟩
    have ha1 : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1 := by decide
    have hx1 : (Multiplicative.ofAdd (2 : ℤ) : Multiplicative ℤ) ≠ 1 := by decide
    let wd : Word fam :=
      { toList := [⟨false, Multiplicative.ofAdd 1⟩, ⟨true, Multiplicative.ofAdd 2⟩,
          ⟨false, (Multiplicative.ofAdd 1)⁻¹⟩]
        ne_one := fun l hl ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl
          exacts [ha1, hx1, inv_ne_one.mpr ha1]
        chain_ne := List.isChain_cons_cons.mpr ⟨by decide, List.isChain_pair.mpr (by decide)⟩ }
    have hprod : wd.prod = y := by simp [wd, Word.prod, y, a, x₂, mul_assoc]
    have hlen3 : wordLen y = 3 := by rw [← hprod, wordLen_def, toWord_prod]; rfl
    have hlen1 : wordLen (of (M := fam) (i := true) g) ≤ 1 :=
      wordLen_le_one_iff.mpr (Or.inr ⟨true, g, rfl⟩)
    rw [hg] at hlen1
    omega
  have hy_not_H₀ : (⟨y, hy_H⟩ : H) ∉ H₀ := fun hy ↦ hy_not_range hy.2
  have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
    have hsup : H₀ = ⊤ := by
      have htop := hInt.sup_eq_top
      rwa [hbot, sup_bot_eq] at htop
    exact hy_not_H₀ (hsup ▸ _root_.Subgroup.mem_top _)
  have hntK : Nontrivial K := by
    by_contra hnt
    apply hK_ne_bot
    ext k
    simp only [_root_.Subgroup.mem_bot]
    exact ⟨fun hk ↦ congrArg Subtype.val
        ((not_nontrivial_iff_subsingleton.mp hnt).elim (⟨k, hk⟩ : K) 1),
      by rintro rfl; exact K.one_mem⟩
  exact ⟨⟨R, hR, doubleRep_one H true R hR⟩, K, hInt, hntH₀, hntK⟩

/-- Negative witness: on `CoprodI (fun _ : Bool ↦ Multiplicative ℤ)` with
`H = Subgroup.normalClosure {of (i := true) (Multiplicative.ofAdd 2)}`, the element
`of (i := true) (Multiplicative.ofAdd 1)` represents the identity double coset yet fails
`H.IsDoubleRep true R D` for every `R` and `D` because `lastFactorIdx` is `some true`. -/
private theorem not_isDoubleRep_of_bool_int_witness :
    let fam : Bool → Type := fun _ ↦ Multiplicative ℤ
    let H : _root_.Subgroup (CoprodI fam) :=
      _root_.Subgroup.normalClosure {of (M := fam) (i := true) (Multiplicative.ofAdd (2 : ℤ))}
    let s₀ : CoprodI fam := of (M := fam) (i := true) (Multiplicative.ofAdd (1 : ℤ))
    DoubleCoset.mk H (of (M := fam) (i := true)).range s₀ =
      DoubleCoset.mk H (of (M := fam) (i := true)).range 1 ∧
    s₀ ≠ 1 ∧
    lastFactorIdx s₀ = some true ∧
    ∀ (R : Quotient (QuotientGroup.rightRel H) → CoprodI fam)
      (D : DoubleCoset.Quotient (H : Set (CoprodI fam)) (of (M := fam) (i := true)).range),
      ¬ IsDoubleRep H true R D s₀ := by
  let fam : Bool → Type := fun _ ↦ Multiplicative ℤ
  let H : _root_.Subgroup (CoprodI fam) :=
    _root_.Subgroup.normalClosure {of (M := fam) (i := true) (Multiplicative.ofAdd (2 : ℤ))}
  let s₀ : CoprodI fam := of (M := fam) (i := true) (Multiplicative.ofAdd (1 : ℤ))
  have h1 : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) ≠ 1 := by decide
  have hs₀_ne : s₀ ≠ 1 := fun h ↦ by
    dsimp only [s₀] at h
    rw [← (of (M := fam) (i := true)).map_one] at h
    exact h1 (of_injective true h)
  have hs₀_idx : lastFactorIdx s₀ = some true := lastFactorIdx_of_ne_one h1
  have hdc : DoubleCoset.mk H (of (M := fam) (i := true)).range s₀ =
      DoubleCoset.mk H (of (M := fam) (i := true)).range 1 := by
    rw [← one_mul s₀]
    exact DoubleCoset.mk_mul_mem (H := H) (K := (of (M := fam) (i := true)).range)
      ⟨s₀, Multiplicative.ofAdd (1 : ℤ), rfl⟩ 1
  refine ⟨hdc, hs₀_ne, hs₀_idx, fun R D hrep ↦ ?_⟩
  rcases hrep.2.2 with h1' | hne
  · exact hs₀_ne h1'
  · exact hne hs₀_idx

end Witnesses

end Subgroup

end PaperLib

end
