module

public import PaperLib.Computability.Halting.Completeness
public import TauCeti.Computability.Join
public import TauCeti.Computability.Simple.Lowness
public import TauCeti.Computability.Simple.Post

import Mathlib.Data.Set.Finite.Lattice
import TauCeti.Computability.RE
import TauCeti.Computability.RecursiveIn

/-!
# Effectively Immune and Effectively Simple Sets, Lattice Closure, and Martin's Completeness Theorem

This module develops Boolean-algebraic, finite-modification, computable-preimage, and parity-join
closure properties of immune and simple sets (`Set.Immune`, `Set.Simple`), introduces effectively
immune and effectively simple sets of natural numbers (`Set.EffectivelyImmune`,
`Set.EffectivelySimple`), proves that Post's canonical simple set `TauCeti.postSimpleSet` is
effectively simple, and establishes Martin's Turing completeness theorem: every effectively simple
set has Turing degree equal to the halting degree `(∅ : Set ℕ).jump`. Combining Martin's theorem
with Soare's low simple set `TauCeti.lowSimpleSet` separates simple sets from effectively simple
sets.

## Main declarations

- `Set.Finite.computablePred_mem`, `Set.Finite.rePred_union`, `Set.Finite.rePred_sdiff`,
  `Set.infinite_of_not_computablePred`: computability of finite sets, finite-perturbation closure
  of c.e. sets, and infinitude of non-computable sets over `Primcodable` types.
- `Set.Immune.union_finite`, `Set.Immune.diff_finite`, `Set.immune_congr_symmDiff_finite`:
  invariance of immunity under finite set modifications and finite symmetric difference.
- `Set.Immune.preimage_of_finite_fibers`, `Set.Immune.preimage_of_injective`: pullback of immunity
  along computable maps with finite fibers (in particular, injective computable maps) when the
  preimage is infinite.
- `Set.Simple.inter`, `Set.Simple.union_of_rePred`, `Set.Simple.union_finite`,
  `Set.Simple.diff_finite`, `Set.simple_congr_symmDiff_finite`: filter and finite-modification
  closure of simple sets in the lattice of c.e. sets.
- `Set.compl_join`, `Set.immune_join_iff`, `Set.Simple.join`, `Set.simple_join_iff`,
  `Set.simple_join_iff_of_infinite_compl`: parity-join characterizations of immunity and
  simplicity on `Set ℕ`.
- `Set.EffectivelyImmune`, `Set.EffectivelySimple`, `Set.effectivelyImmune_iff_forall_code`:
  effectively immune and effectively simple sets of natural numbers.
- `Set.EffectivelyImmune.union_finite`, `Set.EffectivelyImmune.diff_finite`,
  `Set.EffectivelySimple.union_finite`, `Set.EffectivelySimple.diff_finite`: finite-modification
  closure of effective immunity and effective simplicity.
- `TauCeti.subset_Iic_of_dom_subset_compl_postSimpleSet`,
  `TauCeti.finite_and_ncard_le_of_dom_subset_compl_postSimpleSet`,
  `TauCeti.effectivelyImmune_compl_postSimpleSet`, `TauCeti.effectivelySimple_postSimpleSet`,
  `Set.not_effectivelyImmune_univ`, `Set.not_effectivelySimple_empty`: Post's simple set is
  effectively simple with linear witness bound `e ↦ 2 * e + 1`, while `Set.univ` is not effectively
  immune and `∅` is not effectively simple.
- `Nat.Partrec.Code.exists_primrec_eval_eq`: parameterized Kleene recursion theorem producing a
  primitive recursive family of partial recursive codes.
- `Set.EffectivelySimple.jump_empty_turingReducible`,
  `Set.EffectivelySimple.turingEquivalent_jump_empty`: Martin's theorem that every effectively
  simple set is Turing complete among c.e. sets.
- `Set.Low.not_effectivelySimple`, `TauCeti.not_effectivelySimple_lowSimpleSet`,
  `TauCeti.not_effectivelyImmune_compl_lowSimpleSet`,
  `Set.exists_simple_and_not_effectivelySimple`, `Set.exists_immune_and_not_effectivelyImmune`:
  no low set is effectively simple, separating simple sets from effectively simple sets and immune
  sets from effectively immune sets.
-/

public section

open Encodable Denumerable

/-! ### Closure of computably enumerable predicates and finite sets -/

namespace Set

private lemma eq_union_diff_of_sets {γ : Type*} (X Y : Set γ) :
    (X ∪ (Y \ X)) \ (X \ Y) = Y := by
  ext z; by_cases hzX : z ∈ X <;> by_cases hzY : z ∈ Y <;> simp [hzX, hzY]

section LatticeClosure

variable {α β : Type*} [Primcodable α] [Primcodable β]

private lemma rePred_or {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a ↦ p a ∨ q a := by
  obtain ⟨k, hk, hdom⟩ := Partrec.merge' hp hq
  exact hk.dom_re.of_eq fun a ↦ (hdom a).2.trans (by simp [Part.assert])

private lemma rePred_image {W : Set α} (hW : REPred (· ∈ W)) {f : α → β} (hf : Computable f) :
    REPred (· ∈ f '' W) := by
  have hmap : Partrec fun p : ℕ × α ↦
      (Part.assert (p.2 ∈ W) fun _ ↦ Part.some ()).map fun _ ↦ encode (f p.2) :=
    (Partrec.comp hW Computable.snd).map
      (Computable.encode.comp (hf.comp (Computable.snd.comp Computable.fst))).to₂
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.bind Computable.decode.ofOption hmap.to₂))
  have hpred : PrimrecPred fun q : β × ℕ ↦
      c.evaln q.2.unpair.1 q.2.unpair.2 = some (encode q.1) :=
    Primrec.eq.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        (((Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).pair
          (Primrec.const c)).pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
      (Primrec.option_some.comp (Primrec.encode.comp Primrec.fst))
  refine (ComputablePred.rePred_exists
    (p := fun y n ↦ c.evaln n.unpair.1 n.unpair.2 = some (encode y))
    hpred.computablePred).of_eq fun y ↦ ?_
  constructor
  · rintro ⟨n, hn⟩
    have hmem := hc ▸ Nat.Partrec.Code.evaln_sound hn
    simp only [Part.mem_bind_iff, Part.mem_ofOption, Part.mem_map_iff,
      Part.mem_assert_iff, Part.mem_some_iff, exists_const] at hmem
    obtain ⟨x, -, ⟨hxW, -⟩, hxy⟩ := hmem
    exact ⟨x, hxW, encode_injective hxy⟩
  · rintro ⟨x, hxW, rfl⟩
    have hmem : encode (f x) ∈ c.eval (encode x) := by rw [hc]; simp [hxW]
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    exact ⟨Nat.pair k (encode x), by simpa using hk⟩

/-- Membership in any finite subset of a `Primcodable` type is computable. -/
theorem Finite.computablePred_mem {F : Set α} (hF : F.Finite) : ComputablePred (· ∈ F) := by
  classical
  let m : ℕ := Finset.equivBitIndices.symm (hF.toFinset.image encode)
  refine (Primrec.mem_equivBitIndices.comp (Primrec.const m)
    Primrec.encode).computablePred.of_eq fun x ↦ ?_
  simp only [m, Finset.equivBitIndices.apply_symm_apply, Finset.mem_image,
    encode_inj, exists_eq_right, Finite.mem_toFinset]

/-- Adjoining a finite set to a computably enumerable subset of a `Primcodable` type preserves
computable enumerability. -/
theorem Finite.rePred_union {W F : Set α} (hW : REPred (· ∈ W)) (hF : F.Finite) :
    REPred (· ∈ W ∪ F) :=
  rePred_or hW hF.computablePred_mem.to_re

/-- Removing a finite set from a computably enumerable subset of a `Primcodable` type preserves
computable enumerability. -/
theorem Finite.rePred_sdiff {W F : Set α} (hW : REPred (· ∈ W)) (hF : F.Finite) :
    REPred (· ∈ W \ F) :=
  hW.and hF.computablePred_mem.not.to_re

/-- Any subset of a `Primcodable` type whose membership predicate is not computable is infinite. -/
theorem infinite_of_not_computablePred {S : Set α} (hnc : ¬ComputablePred (· ∈ S)) : S.Infinite :=
  fun hfin ↦ hnc hfin.computablePred_mem

/-- Adjoining a finite set to an immune set preserves immunity. -/
theorem Immune.union_finite {X F : Set α} (hX : X.Immune) (hF : F.Finite) : (X ∪ F).Immune := by
  refine ⟨hX.infinite.mono subset_union_left, fun W hW hWinf hsub ↦ ?_⟩
  exact hX.not_subset (W \ F) (hF.rePred_sdiff hW) (hWinf.sdiff hF) fun x hx ↦
    (hsub hx.1).resolve_right hx.2

/-- Removing a finite set from an immune set preserves immunity. -/
theorem Immune.diff_finite {X F : Set α} (hX : X.Immune) (hF : F.Finite) : (X \ F).Immune :=
  hX.mono sdiff_subset (hX.infinite.sdiff hF)

/-- Immunity is invariant under finite symmetric difference. -/
theorem immune_congr_symmDiff_finite {X Y : Set α} (h : (symmDiff X Y).Finite) :
    X.Immune ↔ Y.Immune := by
  rw [symmDiff_def] at h
  have hXY : (X \ Y).Finite := h.subset subset_union_left
  have hYX : (Y \ X).Finite := h.subset subset_union_right
  exact ⟨fun hX ↦ eq_union_diff_of_sets X Y ▸ (hX.union_finite hYX).diff_finite hXY,
    fun hY ↦ eq_union_diff_of_sets Y X ▸ (hY.union_finite hXY).diff_finite hYX⟩

/-- Immunity pulls back along any computable map with finite fibers whenever the preimage is
infinite. -/
theorem Immune.preimage_of_finite_fibers {Y : Set β} {f : α → β} (hY : Y.Immune)
    (hf : Computable f) (hfib : ∀ y : β, (f ⁻¹' {y}).Finite) (hinf : (f ⁻¹' Y).Infinite) :
    (f ⁻¹' Y).Immune := by
  refine ⟨hinf, fun W hW hWinf hWY ↦ ?_⟩
  have himg_inf : (f '' W).Infinite := fun himg_fin ↦
    hWinf ((Set.Finite.biUnion himg_fin fun y _ ↦ hfib y).subset fun x hx ↦
      mem_biUnion (mem_image_of_mem f hx) rfl)
  exact hY.not_subset (f '' W) (rePred_image hW hf) himg_inf (image_subset_iff.mpr hWY)

/-- Immunity pulls back along an injective computable map whenever the preimage is infinite. -/
theorem Immune.preimage_of_injective {Y : Set β} {f : α → β} (hY : Y.Immune)
    (hf : Computable f) (hinj : Function.Injective f) (hinf : (f ⁻¹' Y).Infinite) :
    (f ⁻¹' Y).Immune :=
  hY.preimage_of_finite_fibers hf
    (fun _ ↦ Subsingleton.finite fun _ hx₁ _ hx₂ ↦ hinj (hx₁.trans hx₂.symm)) hinf

/-- The intersection of two simple sets is simple. -/
theorem Simple.inter {A B : Set α} (hA : A.Simple) (hB : B.Simple) : (A ∩ B).Simple := by
  refine ⟨hA.rePred.and hB.rePred,
    ⟨hA.infinite_compl.mono (compl_subset_compl.mpr inter_subset_left),
      fun W hW hWinf hsub ↦ ?_⟩⟩
  by_cases hWA : (W ∩ A).Infinite
  · exact hB.immune_compl.not_subset (W ∩ A) (hW.and hA.rePred) hWA
      fun x hx hxB ↦ hsub hx.1 ⟨hx.2, hxB⟩
  · have hWA_fin : (W ∩ A).Finite := not_infinite.mp hWA
    exact hA.immune_compl.not_subset (W \ (W ∩ A)) (hWA_fin.rePred_sdiff hW)
      (hWinf.sdiff hWA_fin) fun x hx hxA ↦ hx.2 ⟨hx.1, hxA⟩

/-- The union of a simple set with any c.e. set whose union remains coinfinite is simple. -/
theorem Simple.union_of_rePred {A W : Set α} (hA : A.Simple) (hW : REPred (· ∈ W))
    (hinf : (A ∪ W)ᶜ.Infinite) : (A ∪ W).Simple :=
  ⟨rePred_or hA.rePred hW,
    hA.immune_compl.mono (compl_subset_compl.mpr subset_union_left) hinf⟩

/-- Adjoining a finite set to a simple set preserves simplicity. -/
theorem Simple.union_finite {A F : Set α} (hA : A.Simple) (hF : F.Finite) : (A ∪ F).Simple := by
  refine hA.union_of_rePred hF.computablePred_mem.to_re ?_
  have hcompl : (A ∪ F)ᶜ = Aᶜ \ F := by
    ext x; by_cases hxA : x ∈ A <;> by_cases hxF : x ∈ F <;> simp [hxA, hxF]
  exact hcompl ▸ hA.infinite_compl.sdiff hF

/-- Removing a finite set from a simple set preserves simplicity. -/
theorem Simple.diff_finite {A F : Set α} (hA : A.Simple) (hF : F.Finite) : (A \ F).Simple := by
  refine ⟨hF.rePred_sdiff hA.rePred, ?_⟩
  have hcompl : (A \ F)ᶜ = Aᶜ ∪ F := by
    ext x; by_cases hxA : x ∈ A <;> by_cases hxF : x ∈ F <;> simp [hxA, hxF]
  exact hcompl ▸ hA.immune_compl.union_finite hF

/-- Simplicity is invariant under finite symmetric difference. -/
theorem simple_congr_symmDiff_finite {A B : Set α} (h : (symmDiff A B).Finite) :
    A.Simple ↔ B.Simple := by
  rw [symmDiff_def] at h
  have hAB : (A \ B).Finite := h.subset subset_union_left
  have hBA : (B \ A).Finite := h.subset subset_union_right
  exact ⟨fun hA ↦ eq_union_diff_of_sets A B ▸ (hA.union_finite hBA).diff_finite hAB,
    fun hB ↦ eq_union_diff_of_sets B A ▸ (hB.union_finite hAB).diff_finite hBA⟩

end LatticeClosure

/-! ### Parity-join closure and non-vacuity witnesses on `Set ℕ` -/

section JoinClosure

/-- The complement of the parity join of two sets of naturals is the parity join of their
complements. -/
theorem compl_join (A B : Set ℕ) : (A.join B)ᶜ = Aᶜ.join Bᶜ := by
  ext n; rw [mem_compl_iff, mem_join, mem_join]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]

private lemma injective_two_mul : Function.Injective (fun x : ℕ ↦ 2 * x) :=
  fun _ _ h ↦ by dsimp only at h; omega

private lemma injective_two_mul_add_one : Function.Injective (fun x : ℕ ↦ 2 * x + 1) :=
  fun _ _ h ↦ by dsimp only at h; omega

private lemma preimage_two_mul_join (X Y : Set ℕ) : (fun x ↦ 2 * x) ⁻¹' (X.join Y) = X := by
  ext x; simp only [mem_preimage, two_mul_mem_join]

private lemma preimage_two_mul_add_one_join (X Y : Set ℕ) :
    (fun x ↦ 2 * x + 1) ⁻¹' (X.join Y) = Y := by
  ext x; simp only [mem_preimage, two_mul_add_one_mem_join]

private lemma join_subset_image_union (X Y : Set ℕ) :
    X.join Y ⊆ (fun x ↦ 2 * x) '' X ∪ (fun x ↦ 2 * x + 1) '' Y := by
  intro n hn
  rcases mem_join.mp hn with ⟨hn0, hx⟩ | ⟨hn1, hy⟩
  · exact Or.inl ⟨n / 2, hx, by dsimp only; omega⟩
  · exact Or.inr ⟨n / 2, hy, by dsimp only; omega⟩

private lemma infinite_join_iff {X Y : Set ℕ} :
    (X.join Y).Infinite ↔ X.Infinite ∨ Y.Infinite := by
  constructor
  · intro hinf
    by_contra hor
    push Not at hor
    exact hinf (((hor.1.image _).union (hor.2.image _)).subset (join_subset_image_union X Y))
  · rintro (hX | hY)
    · refine (hX.image injective_two_mul.injOn).mono ?_
      rintro _ ⟨x, hx, rfl⟩; exact two_mul_mem_join.mpr hx
    · refine (hY.image injective_two_mul_add_one.injOn).mono ?_
      rintro _ ⟨y, hy, rfl⟩; exact two_mul_add_one_mem_join.mpr hy

private lemma rePred_mem_join_iff {A B : Set ℕ} :
    REPred (· ∈ A.join B) ↔ REPred (· ∈ A) ∧ REPred (· ∈ B) := by
  constructor
  · intro h
    have h₀ : REPred (fun x ↦ 2 * x ∈ A.join B) := Partrec.comp h Primrec.nat_double.to_comp
    have h₁ : REPred (fun x ↦ 2 * x + 1 ∈ A.join B) :=
      Partrec.comp h Primrec.nat_double_succ.to_comp
    exact ⟨h₀.of_eq (fun _ ↦ two_mul_mem_join), h₁.of_eq (fun _ ↦ two_mul_add_one_mem_join)⟩
  · rintro ⟨hA, hB⟩
    have hdiv : Computable fun n : ℕ ↦ n / 2 :=
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
    have hA_div : REPred (fun n ↦ n / 2 ∈ A) := Partrec.comp hA hdiv
    have hB_div : REPred (fun n ↦ n / 2 ∈ B) := Partrec.comp hB hdiv
    have hmod0 : ComputablePred fun n : ℕ ↦ n % 2 = 0 :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).computablePred
    have hmod1 : ComputablePred fun n : ℕ ↦ n % 2 = 1 :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 1)).computablePred
    exact (rePred_or (hmod0.to_re.and hA_div) (hmod1.to_re.and hB_div)).of_eq
      fun _ ↦ mem_join.symm

/-- The parity join `X ⊕ Y` is immune if and only if at least one of `X` or `Y` is infinite and
each infinite component is immune. -/
theorem immune_join_iff {X Y : Set ℕ} :
    (X.join Y).Immune ↔
      (X.Infinite ∨ Y.Infinite) ∧ (X.Infinite → X.Immune) ∧ (Y.Infinite → Y.Immune) := by
  constructor
  · intro h
    refine ⟨infinite_join_iff.mp h.infinite, fun hX ↦ ?_, fun hY ↦ ?_⟩
    · rw [← preimage_two_mul_join X Y] at hX ⊢
      exact h.preimage_of_injective Primrec.nat_double.to_comp injective_two_mul hX
    · rw [← preimage_two_mul_add_one_join X Y] at hY ⊢
      exact h.preimage_of_injective Primrec.nat_double_succ.to_comp injective_two_mul_add_one hY
  · rintro ⟨hor, hX, hY⟩
    refine ⟨infinite_join_iff.mpr hor, fun W hW hWinf hsub ↦ ?_⟩
    let W₀ : Set ℕ := (fun x ↦ 2 * x) ⁻¹' W
    let W₁ : Set ℕ := (fun x ↦ 2 * x + 1) ⁻¹' W
    have hW₀_re : REPred (· ∈ W₀) := Partrec.comp hW Primrec.nat_double.to_comp
    have hW₁_re : REPred (· ∈ W₁) := Partrec.comp hW Primrec.nat_double_succ.to_comp
    have hW₀X : W₀ ⊆ X := fun x hx ↦ two_mul_mem_join.mp (hsub hx)
    have hW₁Y : W₁ ⊆ Y := fun x hx ↦ two_mul_add_one_mem_join.mp (hsub hx)
    have hcov : W ⊆ (fun x ↦ 2 * x) '' W₀ ∪ (fun x ↦ 2 * x + 1) '' W₁ := fun n hn ↦ by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact Or.inl ⟨k, hn, rfl⟩
      · exact Or.inr ⟨k, hn, rfl⟩
    by_cases hW₀_inf : W₀.Infinite
    · exact (hX (hW₀_inf.mono hW₀X)).not_subset W₀ hW₀_re hW₀_inf hW₀X
    · have hW₁_inf : W₁.Infinite := fun hW₁_fin ↦
        hWinf ((((not_infinite.mp hW₀_inf).image _).union (hW₁_fin.image _)).subset hcov)
      exact (hY (hW₁_inf.mono hW₁Y)).not_subset W₁ hW₁_re hW₁_inf hW₁Y

/-- The parity join of two simple sets is simple. -/
theorem Simple.join {A B : Set ℕ} (hA : A.Simple) (hB : B.Simple) : (A.join B).Simple := by
  refine ⟨rePred_mem_join_iff.mpr ⟨hA.rePred, hB.rePred⟩, ?_⟩
  rw [compl_join]
  exact immune_join_iff.mpr ⟨Or.inl hA.infinite_compl,
    fun _ ↦ hA.immune_compl, fun _ ↦ hB.immune_compl⟩

/-- The parity join `A ⊕ B` is simple if and only if at least one of `A` or `B` is simple and
each of `A` and `B` is either simple or cofinite. -/
theorem simple_join_iff {A B : Set ℕ} :
    (A.join B).Simple ↔
      (A.Simple ∨ B.Simple) ∧ (A.Simple ∨ Aᶜ.Finite) ∧ (B.Simple ∨ Bᶜ.Finite) := by
  classical
  have hcofin_re : ∀ {S : Set ℕ}, Sᶜ.Finite → REPred (· ∈ S) := fun hS ↦
    (hS.computablePred_mem.not.of_eq fun _ ↦ not_not).to_re
  constructor
  · intro h
    obtain ⟨hA_re, hB_re⟩ := rePred_mem_join_iff.mp h.rePred
    obtain ⟨hor, hAc, hBc⟩ := immune_join_iff.mp (compl_join A B ▸ h.immune_compl)
    have hA_or : A.Simple ∨ Aᶜ.Finite :=
      if hAinf : Aᶜ.Infinite then Or.inl ⟨hA_re, hAc hAinf⟩ else Or.inr (not_infinite.mp hAinf)
    have hB_or : B.Simple ∨ Bᶜ.Finite :=
      if hBinf : Bᶜ.Infinite then Or.inl ⟨hB_re, hBc hBinf⟩ else Or.inr (not_infinite.mp hBinf)
    exact ⟨hor.imp (fun hAinf ↦ ⟨hA_re, hAc hAinf⟩) (fun hBinf ↦ ⟨hB_re, hBc hBinf⟩),
      hA_or, hB_or⟩
  · rintro ⟨hor, hA_or, hB_or⟩
    refine ⟨rePred_mem_join_iff.mpr
      ⟨hA_or.elim Simple.rePred hcofin_re, hB_or.elim Simple.rePred hcofin_re⟩, ?_⟩
    exact compl_join A B ▸ immune_join_iff.mpr ⟨hor.imp Simple.infinite_compl Simple.infinite_compl,
      fun hAinf ↦ (hA_or.resolve_right hAinf).immune_compl,
      fun hBinf ↦ (hB_or.resolve_right hBinf).immune_compl⟩

/-- For coinfinite sets `A, B : Set ℕ`, `A ⊕ B` is simple if and only if both `A` and `B` are
simple. -/
theorem simple_join_iff_of_infinite_compl {A B : Set ℕ}
    (hA : Aᶜ.Infinite) (hB : Bᶜ.Infinite) : (A.join B).Simple ↔ A.Simple ∧ B.Simple := by
  rw [simple_join_iff]
  exact ⟨fun ⟨_, hA_or, hB_or⟩ ↦ ⟨hA_or.resolve_right hA, hB_or.resolve_right hB⟩,
    fun ⟨hAs, hBs⟩ ↦ ⟨Or.inl hAs, Or.inl hAs, Or.inl hBs⟩⟩

/-- Non-vacuity witness: there exists a simple set of natural numbers. -/
theorem exists_simple_nat : ∃ A : Set ℕ, A.Simple :=
  ⟨TauCeti.postSimpleSet, TauCeti.simple_postSimpleSet⟩

/-- Non-tautology witness: there exists a set of natural numbers that is not simple. -/
theorem exists_not_simple_nat : ∃ A : Set ℕ, ¬A.Simple :=
  ⟨∅, fun h ↦ h.not_computablePred finite_empty.computablePred_mem⟩

/-- Non-vacuity witness: there exists an immune set of natural numbers. -/
theorem exists_immune_nat : ∃ X : Set ℕ, X.Immune :=
  ⟨TauCeti.postSimpleSetᶜ, TauCeti.simple_postSimpleSet.immune_compl⟩

/-- Non-tautology witness: there exists a set of natural numbers that is not immune. -/
theorem exists_not_immune_nat : ∃ X : Set ℕ, ¬X.Immune :=
  ⟨∅, fun h ↦ h.infinite finite_empty⟩

end JoinClosure

/-! ### Effectively immune and effectively simple sets -/

section EffectiveDefs

/-- A set `X : Set ℕ` is **effectively immune** if it is infinite and admits a computable bound
`g : ℕ → ℕ` such that every c.e. subset `W_e ⊆ X` is finite with cardinality at most `g e`. -/
def EffectivelyImmune (X : Set ℕ) : Prop :=
  X.Infinite ∧ ∃ g : ℕ → ℕ, Computable g ∧
    ∀ e : ℕ, {x | ((ofNat Nat.Partrec.Code e).eval x).Dom} ⊆ X →
      {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.Finite ∧
        {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.ncard ≤ g e

/-- Definitional unfolding of `Set.EffectivelyImmune`. -/
theorem effectivelyImmune_def (X : Set ℕ) :
    X.EffectivelyImmune = (X.Infinite ∧ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ e : ℕ, {x | ((ofNat Nat.Partrec.Code e).eval x).Dom} ⊆ X →
        {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.Finite ∧
          {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.ncard ≤ g e) :=
  (rfl)

/-- Equivalence characterization of `Set.EffectivelyImmune` via a computable domain-size bound. -/
@[simp, grind =]
theorem effectivelyImmune_iff {X : Set ℕ} :
    X.EffectivelyImmune ↔ X.Infinite ∧ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ e : ℕ, {x | ((ofNat Nat.Partrec.Code e).eval x).Dom} ⊆ X →
        {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.Finite ∧
          {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.ncard ≤ g e :=
  Iff.rfl

/-- Effective immunity characterized directly over codes `c : Nat.Partrec.Code` via a computable
bound `h : Nat.Partrec.Code → ℕ`. -/
theorem effectivelyImmune_iff_forall_code {X : Set ℕ} :
    X.EffectivelyImmune ↔ X.Infinite ∧ ∃ h : Nat.Partrec.Code → ℕ, Computable h ∧
      ∀ c : Nat.Partrec.Code, {x | (c.eval x).Dom} ⊆ X →
        {x | (c.eval x).Dom}.Finite ∧ {x | (c.eval x).Dom}.ncard ≤ h c := by
  rw [effectivelyImmune_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨g, hg, hbound⟩
    refine ⟨fun c ↦ g (encode c), hg.comp Computable.encode, fun c hc ↦ ?_⟩
    simpa [ofNat_encode] using hbound (encode c) (by simpa [ofNat_encode] using hc)
  · rintro ⟨h, hh, hbound⟩
    exact ⟨fun e ↦ h (ofNat Nat.Partrec.Code e), hh.comp (Computable.ofNat Nat.Partrec.Code),
      fun e he ↦ hbound (ofNat Nat.Partrec.Code e) he⟩

/-- A set `A : Set ℕ` is **effectively simple** if it is computably enumerable and its complement
`Aᶜ` is effectively immune. -/
def EffectivelySimple (A : Set ℕ) : Prop :=
  REPred (· ∈ A) ∧ Aᶜ.EffectivelyImmune

/-- Definitional unfolding of `Set.EffectivelySimple`. -/
theorem effectivelySimple_def (A : Set ℕ) :
    A.EffectivelySimple = (REPred (· ∈ A) ∧ Aᶜ.EffectivelyImmune) :=
  (rfl)

/-- Equivalence characterization of `Set.EffectivelySimple` as c.e. with effectively immune
complement. -/
@[simp, grind =]
theorem effectivelySimple_iff {A : Set ℕ} :
    A.EffectivelySimple ↔ REPred (· ∈ A) ∧ Aᶜ.EffectivelyImmune :=
  Iff.rfl

/-- Every effectively immune set is infinite. -/
theorem EffectivelyImmune.infinite {X : Set ℕ} (hX : X.EffectivelyImmune) : X.Infinite :=
  hX.1

/-- Every effectively immune set is immune. -/
theorem EffectivelyImmune.immune {X : Set ℕ} (hX : X.EffectivelyImmune) : X.Immune := by
  obtain ⟨hinf, h, -, hbound⟩ := effectivelyImmune_iff_forall_code.mp hX
  refine ⟨hinf, fun W hW hWinf hWX ↦ ?_⟩
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hW
  have hWc : {x | (c.eval x).Dom} = W := Set.ext fun x ↦ (hc x).symm
  exact hWinf (hWc ▸ (hbound c (hWc.symm ▸ hWX)).1)

/-- An effectively immune set is not computably enumerable. -/
theorem EffectivelyImmune.not_rePred {X : Set ℕ} (hX : X.EffectivelyImmune) : ¬REPred (· ∈ X) :=
  hX.immune.not_rePred

/-- Every effectively simple set is computably enumerable. -/
theorem EffectivelySimple.rePred {A : Set ℕ} (hA : A.EffectivelySimple) : REPred (· ∈ A) :=
  hA.1

/-- The complement of an effectively simple set is effectively immune. -/
theorem EffectivelySimple.effectivelyImmune_compl {A : Set ℕ} (hA : A.EffectivelySimple) :
    Aᶜ.EffectivelyImmune :=
  hA.2

/-- Every effectively simple set is simple. -/
theorem EffectivelySimple.simple {A : Set ℕ} (hA : A.EffectivelySimple) : A.Simple :=
  ⟨hA.1, hA.2.immune⟩

/-- An effectively simple set is not computable. -/
theorem EffectivelySimple.not_computablePred {A : Set ℕ} (hA : A.EffectivelySimple) :
    ¬ComputablePred (· ∈ A) :=
  hA.simple.not_computablePred

/-- Adjoining a finite set `F` to an effectively immune set `X` preserves effective immunity. -/
theorem EffectivelyImmune.union_finite {X F : Set ℕ}
    (hX : X.EffectivelyImmune) (hF : F.Finite) : (X ∪ F).EffectivelyImmune := by
  classical
  obtain ⟨hinf, h, hh_comp, hbound⟩ := effectivelyImmune_iff_forall_code.mp hX
  have hnotF : REPred (fun x : ℕ ↦ x ∉ F) := hF.computablePred_mem.not.to_re
  let f : ℕ →. ℕ := fun n ↦
    ((ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2).bind fun y ↦
      (Part.assert (n.unpair.2 ∉ F) fun _ ↦ Part.some ()).map fun _ ↦ y
  have hf_eval : Partrec fun n : ℕ ↦ (ofNat Nat.Partrec.Code n.unpair.1).eval n.unpair.2 :=
    Nat.Partrec.Code.eval_part.comp
      ((Computable.ofNat Nat.Partrec.Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  have hf_guard : Partrec fun p : ℕ × ℕ ↦
      (Part.assert (p.1.unpair.2 ∉ F) fun _ ↦ Part.some ()).map fun _ ↦ p.2 :=
    (Partrec.comp hnotF (Computable.snd.comp (Computable.unpair.comp Computable.fst))).map
      (Computable.snd.comp Computable.fst).to₂
  obtain ⟨cf, hcf⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.bind hf_eval hf_guard.to₂))
  let d : Nat.Partrec.Code → Nat.Partrec.Code := fun c ↦ cf.curry (encode c)
  have hd_prim : Primrec d :=
    Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const cf) Primrec.encode
  have hd_dom : ∀ (c : Nat.Partrec.Code) (x : ℕ),
      ((d c).eval x).Dom ↔ (c.eval x).Dom ∧ x ∉ F := fun c x ↦ by
    dsimp only [d]; rw [Nat.Partrec.Code.eval_curry, hcf]
    dsimp only [f]; rw [Nat.unpair_pair, ofNat_encode]
    by_cases hxF : x ∉ F <;> simp [hxF, Part.assert]
  refine effectivelyImmune_iff_forall_code.mpr
    ⟨hinf.mono subset_union_left, fun c ↦ h (d c) + F.ncard,
      Primrec.nat_add.to_comp.comp (hh_comp.comp hd_prim.to_comp) (Computable.const F.ncard),
      fun c hc ↦ ?_⟩
  have hdiff_eq : {x | ((d c).eval x).Dom} = {x | (c.eval x).Dom} \ F := Set.ext (hd_dom c)
  have hsubX : {x | ((d c).eval x).Dom} ⊆ X := by
    rw [hdiff_eq]; exact fun x hx ↦ (hc hx.1).resolve_right hx.2
  obtain ⟨hfin_d, hcard_d⟩ := hbound (d c) hsubX
  rw [hdiff_eq] at hfin_d hcard_d
  have hcov : {x | (c.eval x).Dom} ⊆ ({x | (c.eval x).Dom} \ F) ∪ F := fun x hx ↦
    if hxF : x ∈ F then Or.inr hxF else Or.inl ⟨hx, hxF⟩
  have hfin_u : (({x | (c.eval x).Dom} \ F) ∪ F).Finite := hfin_d.union hF
  exact ⟨hfin_u.subset hcov, (ncard_le_ncard hcov hfin_u).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_right hcard_d F.ncard))⟩

/-- Removing a finite set from an effectively immune set preserves effective immunity. -/
theorem EffectivelyImmune.diff_finite {X F : Set ℕ}
    (hX : X.EffectivelyImmune) (hF : F.Finite) : (X \ F).EffectivelyImmune := by
  obtain ⟨hinf, g, hg, hbound⟩ := effectivelyImmune_iff.mp hX
  exact effectivelyImmune_iff.mpr
    ⟨hinf.sdiff hF, g, hg, fun e he ↦ hbound e (he.trans sdiff_subset)⟩

/-- Adjoining a finite set to an effectively simple set preserves effective simplicity. -/
theorem EffectivelySimple.union_finite {A F : Set ℕ}
    (hA : A.EffectivelySimple) (hF : F.Finite) : (A ∪ F).EffectivelySimple := by
  refine ⟨hF.rePred_union hA.rePred, ?_⟩
  have hcompl : (A ∪ F)ᶜ = Aᶜ \ F := by
    ext x; by_cases hxA : x ∈ A <;> by_cases hxF : x ∈ F <;> simp [hxA, hxF]
  exact hcompl ▸ hA.effectivelyImmune_compl.diff_finite hF

/-- Removing a finite set from an effectively simple set preserves effective simplicity. -/
theorem EffectivelySimple.diff_finite {A F : Set ℕ}
    (hA : A.EffectivelySimple) (hF : F.Finite) : (A \ F).EffectivelySimple := by
  refine ⟨hF.rePred_sdiff hA.rePred, ?_⟩
  have hcompl : (A \ F)ᶜ = Aᶜ ∪ F := by
    ext x; by_cases hxA : x ∈ A <;> by_cases hxF : x ∈ F <;> simp [hxA, hxF]
  exact hcompl ▸ hA.effectivelyImmune_compl.union_finite hF

end EffectiveDefs

end Set

/-! ### Post's simple set is effectively simple -/

namespace TauCeti

/-- If the domain `W_e` of the `e`-th partial computable program is disjoint from
`postSimpleSet`, then every element of `W_e` is at most `2 * e`. -/
theorem subset_Iic_of_dom_subset_compl_postSimpleSet {e : ℕ}
    (h : {x | ((ofNat Nat.Partrec.Code e).eval x).Dom} ⊆ postSimpleSetᶜ) :
    {x | ((ofNat Nat.Partrec.Code e).eval x).Dom} ⊆ Set.Iic (2 * e) := by
  intro x hx
  rw [Set.mem_Iic]
  by_contra hgt
  have hdom : (postWitness e).Dom :=
    postWitness_dom_iff.mpr ⟨x, Nat.lt_of_not_ge hgt, hx⟩
  have hmem := Part.get_mem hdom
  exact h (postWitness_spec hmem).2 (mem_postSimpleSet.mpr ⟨e, hmem⟩)

/-- If the domain `W_e` of the `e`-th partial computable program is disjoint from
`postSimpleSet`, then `W_e` is finite of cardinality at most `2 * e + 1`. -/
theorem finite_and_ncard_le_of_dom_subset_compl_postSimpleSet {e : ℕ}
    (h : {x | ((ofNat Nat.Partrec.Code e).eval x).Dom} ⊆ postSimpleSetᶜ) :
    {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.Finite ∧
      {x | ((ofNat Nat.Partrec.Code e).eval x).Dom}.ncard ≤ 2 * e + 1 := by
  have hsub := subset_Iic_of_dom_subset_compl_postSimpleSet h
  refine ⟨(Set.finite_Iic (2 * e)).subset hsub,
    (Set.ncard_le_ncard hsub (Set.finite_Iic (2 * e))).trans_eq ?_⟩
  rw [← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]

/-- The complement of Post's simple set is effectively immune with linear witness bound
`e ↦ 2 * e + 1`. -/
theorem effectivelyImmune_compl_postSimpleSet : postSimpleSetᶜ.EffectivelyImmune :=
  ⟨infinite_compl_postSimpleSet, fun e ↦ 2 * e + 1,
    (Primrec.succ.comp Primrec.nat_double).to_comp, fun e he ↦
      finite_and_ncard_le_of_dom_subset_compl_postSimpleSet (e := e) he⟩

/-- Post's simple set is effectively simple. -/
theorem effectivelySimple_postSimpleSet : postSimpleSet.EffectivelySimple :=
  ⟨rePred_mem_postSimpleSet, effectivelyImmune_compl_postSimpleSet⟩

end TauCeti

namespace Set

/-- The universal set `Set.univ : Set ℕ` is not effectively immune. -/
theorem not_effectivelyImmune_univ : ¬(Set.univ : Set ℕ).EffectivelyImmune :=
  fun h ↦ h.not_rePred (by simpa using (Computable.const true).computablePred.to_re)

/-- The empty set `∅ : Set ℕ` is not effectively simple. -/
theorem not_effectivelySimple_empty : ¬(∅ : Set ℕ).EffectivelySimple :=
  fun h ↦ not_effectivelyImmune_univ (compl_empty ▸ h.effectivelyImmune_compl)

/-- Non-vacuity witness: there exists an effectively immune set of natural numbers. -/
theorem exists_effectivelyImmune : ∃ X : Set ℕ, X.EffectivelyImmune :=
  ⟨TauCeti.postSimpleSetᶜ, TauCeti.effectivelyImmune_compl_postSimpleSet⟩

/-- Non-tautology witness: there exists a set of natural numbers that is not effectively immune. -/
theorem exists_not_effectivelyImmune : ∃ X : Set ℕ, ¬X.EffectivelyImmune :=
  ⟨Set.univ, not_effectivelyImmune_univ⟩

/-- Non-vacuity witness: there exists an effectively simple set of natural numbers. -/
theorem exists_effectivelySimple : ∃ A : Set ℕ, A.EffectivelySimple :=
  ⟨TauCeti.postSimpleSet, TauCeti.effectivelySimple_postSimpleSet⟩

/-- Non-tautology witness: there exists a set of natural numbers that is not effectively simple. -/
theorem exists_not_effectivelySimple : ∃ A : Set ℕ, ¬A.EffectivelySimple :=
  ⟨∅, not_effectivelySimple_empty⟩

end Set

/-! ### Parameterized Kleene recursion and Martin's Turing completeness theorem -/

namespace Nat.Partrec.Code

/-- **Parameterized Kleene recursion theorem.** Given any partial computable functional
`F : ℕ → Code → ℕ →. ℕ`, there exists a primitive recursive family of codes `d : ℕ → Code` such
that `(d x).eval y = F x (d x) y` for all `x, y : ℕ`. -/
theorem exists_primrec_eval_eq {F : ℕ → Code → ℕ →. ℕ}
    (hF : Partrec fun p : (ℕ × Code) × ℕ ↦ F p.1.1 p.1.2 p.2) :
    ∃ d : ℕ → Code, Primrec d ∧ ∀ x y, (d x).eval y = F x (d x) y := by
  let G : ℕ →. ℕ := fun n ↦
    F n.unpair.2.unpair.1 ((ofNat Code n.unpair.1).curry n.unpair.2.unpair.1) n.unpair.2.unpair.2
  have hs : Primrec fun n : ℕ ↦ n.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hx : Primrec fun n : ℕ ↦ n.unpair.2.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hy : Primrec fun n : ℕ ↦ n.unpair.2.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hcur : Primrec fun n : ℕ ↦ (ofNat Code n.unpair.1).curry n.unpair.2.unpair.1 :=
    primrec₂_curry.comp ((Primrec.ofNat Code).comp hs) hx
  obtain ⟨cG, hcG⟩ := exists_code.mp
    (Partrec.nat_iff.mp (hF.comp ((hx.pair hcur).pair hy).to_comp))
  obtain ⟨self₀, hfp⟩ :=
    fixed_point (primrec₂_curry.comp (_root_.Primrec.const cG) Primrec.encode).to_comp
  refine ⟨fun x ↦ self₀.curry x,
    primrec₂_curry.comp (_root_.Primrec.const self₀) _root_.Primrec.id, fun x y ↦ ?_⟩
  rw [eval_curry, ← hfp, eval_curry, hcG]
  simp

end Nat.Partrec.Code

namespace Set

section MartinsCompleteness

private def haltEmpty (s x : ℕ) : Bool :=
  (TauCeti.Oracle.Single.Code.evaln (fun _ ↦ some 0) s
    (ofNat TauCeti.Oracle.Single.Code x) x).isSome

private lemma primrec₂_haltEmpty : Primrec₂ haltEmpty := by
  have hargs : Primrec fun p : ℕ × ℕ ↦
      ((), p.1, ofNat TauCeti.Oracle.Single.Code p.2, p.2) :=
    (Primrec.const ()).pair (Primrec.fst.pair
      (((Primrec.ofNat TauCeti.Oracle.Single.Code).comp Primrec.snd).pair Primrec.snd))
  exact Primrec.option_isSome.comp
    ((TauCeti.Oracle.Single.Code.primrec_evaln
      (σ := fun (_ : Unit) (_ : ℕ) ↦ some 0) (Primrec.const (some 0)).to₂).comp hargs)

private lemma haltEmpty_mono {s₁ s₂ x : ℕ} (hs : s₁ ≤ s₂) (h : haltEmpty s₁ x = true) :
    haltEmpty s₂ x = true := by
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨d, TauCeti.Oracle.Single.Code.evaln_mono hs hd⟩

private lemma mem_jump_empty_iff_exists_haltEmpty {x : ℕ} :
    x ∈ (∅ : Set ℕ).jump ↔ ∃ s, haltEmpty s x = true := by
  rw [mem_jump, oracle_empty, Part.dom_iff_mem]
  have hcorr : ∀ y, y ∈ TauCeti.Oracle.Single.Code.eval (fun _ ↦ Part.some 0)
      (ofNat TauCeti.Oracle.Single.Code x) x ↔
        ∃ s d, TauCeti.Oracle.Single.Code.evaln (fun _ ↦ some 0) s
          (ofNat TauCeti.Oracle.Single.Code x) x = some d ∧ d.output = y := fun _ ↦
    TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln (by simp [eq_comm])
  simp only [hcorr, haltEmpty, Option.isSome_iff_exists]
  exact ⟨fun ⟨_, s, d, hd, _⟩ ↦ ⟨s, d, hd⟩, fun ⟨s, d, hd⟩ ↦ ⟨d.output, s, d, hd, rfl⟩⟩

private def pickOutside (m k : ℕ) : List ℕ :=
  ((List.range (m + k)).filter fun z ↦ !m.testBit z).take k

private lemma primrec₂_pickOutside : Primrec₂ pickOutside := by
  have htest : PrimrecRel fun (z : ℕ) (p : ℕ × ℕ) ↦ (!p.1.testBit z) = true :=
    Primrec.eq.comp (Primrec.not.comp
      (Primrec.nat_testBit.comp (Primrec.fst.comp Primrec.snd) Primrec.fst))
      (Primrec.const true)
  have hfilt : Primrec fun p : ℕ × ℕ ↦
      (List.range (p.1 + p.2)).filter fun z ↦ !p.1.testBit z :=
    htest.listFilter.comp (Primrec.list_range.comp Primrec.nat_add) Primrec.id
  exact Primrec.list_take.comp Primrec.snd hfilt

private lemma nodup_pickOutside (m k : ℕ) : (pickOutside m k).Nodup :=
  ((List.nodup_range).filter _).take

private lemma length_pickOutside (m k : ℕ) : (pickOutside m k).length = k := by
  let L := (List.range (m + k)).filter fun z ↦ !m.testBit z
  have hsub : Finset.Ico m (m + k) ⊆ L.toFinset := by
    intro z hz
    rw [Finset.mem_Ico] at hz
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    exact ⟨hz.2, by simp [Nat.testBit_eq_false_of_lt (lt_of_le_of_lt hz.1 z.lt_two_pow_self)]⟩
  have hk_le : k ≤ L.length := by
    calc k = (Finset.Ico m (m + k)).card := by simp
      _ ≤ L.toFinset.card := Finset.card_le_card hsub
      _ = L.length := List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  exact List.length_take_of_le hk_le

private lemma ncard_toFinset_pickOutside (m k : ℕ) :
    ((pickOutside m k).toFinset : Set ℕ).ncard = k := by
  rw [ncard_coe_finset, List.toFinset_card_of_nodup (nodup_pickOutside m k), length_pickOutside]

private lemma mem_pickOutside_testBit_false {m k y : ℕ} (hy : y ∈ pickOutside m k) :
    m.testBit y = false := by
  simpa using (List.mem_filter.mp (List.mem_of_mem_take hy)).2

private lemma mem_pickOutside_lt_of_count_ge {m k b y : ℕ}
    (hb : k ≤ ((List.range (b + 1)).filter fun z ↦ !m.testBit z).length)
    (hy : y ∈ pickOutside m k) : y < b + 1 := by
  rcases le_or_gt (m + k) (b + 1) with hle | hgt
  · exact lt_of_lt_of_le (List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take hy)).1) hle
  · have hsplit : m + k = (b + 1) + (m + k - (b + 1)) := by omega
    have htake : pickOutside m k =
        (((List.range (b + 1)).filter fun z ↦ !m.testBit z).take k) := by
      simp only [pickOutside]
      rw [hsplit, List.range_add, List.filter_append, List.take_append_of_le_length hb]
    exact List.mem_range.mp (List.mem_filter.mp (List.mem_of_mem_take (htake ▸ hy))).1

private lemma computableIn_find {O : Set (ℕ →. ℕ)} {p : ℕ → ℕ → Bool}
    (hp : ComputableIn O (fun u : ℕ × ℕ ↦ p u.1 u.2)) (hex : ∀ x, ∃ n, p x n = true) :
    ComputableIn O (fun x ↦ Nat.find (hex x)) := by
  let q : ℕ → ℕ → ℕ := fun x n ↦ bif p x n then 0 else 1
  have hq : ComputableIn₂ O q :=
    (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp hp
  have hrf := (ComputableIn₂.iff_nat.mp hq).rfind
  refine RecursiveIn.iff_nat.mpr (hrf.of_eq fun x ↦ ?_)
  let pred : ℕ →. Bool := fun n ↦ Part.some (p x n)
  have hfn : (fun n ↦ (fun m ↦ decide (m = 0)) <$>
      Part.some (q (Nat.pair x n).unpair.1 (Nat.pair x n).unpair.2)) = pred := by
    funext n
    cases h : p x n <;> simp [q, pred, h]
  exact (congrArg Nat.rfind hfn).trans (Part.eq_some_iff.mpr (Nat.mem_rfind.mpr
    ⟨Part.mem_some_iff.mpr (Nat.find_spec (hex x)).symm, fun {m} hm ↦
      Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hex x) hm)).symm⟩))

private lemma exists_prefix_compl_count_ge {A : Set ℕ} (hAc : Aᶜ.Infinite) (k : ℕ) :
    ∃ b : ℕ,
      decide (k ≤ (((List.range (b + 1)).map (A.indicator 1)).filter (· == 0)).length) = true := by
  obtain ⟨S, hS_sub, hS_card⟩ := hAc.exists_subset_card_eq k
  let b : ℕ := S.sup id
  refine ⟨b, decide_eq_true_eq.mpr ?_⟩
  rw [List.filter_map, List.length_map]
  let L := (List.range (b + 1)).filter ((· == 0) ∘ A.indicator (1 : ℕ → ℕ))
  have hsub : S ⊆ L.toFinset := by
    intro z hz
    rw [List.mem_toFinset, List.mem_filter, List.mem_range]
    have hzb : z ≤ b := Finset.le_sup (f := id) hz
    have hzAc : z ∉ A := hS_sub hz
    exact ⟨Nat.lt_succ_of_le hzb, by simp [Function.comp_apply, hzAc]⟩
  calc k = S.card := hS_card.symm
    _ ≤ L.toFinset.card := Finset.card_le_card hsub
    _ = L.length := List.toFinset_card_of_nodup ((List.nodup_range).filter _)

private lemma exists_stabilization_stage_fn {A : Set ℕ} {A_stage : ℕ → Finset ℕ}
    (hmono : Monotone A_stage) (hcode : Computable fun s ↦ Finset.equivBitIndices.symm (A_stage s))
    (hlimA : TauCeti.Enumeration.stageLimit A_stage = A) (hAc_inf : Aᶜ.Infinite)
    {k : ℕ → ℕ} (hk_comp : Computable k) :
    ∃ (b t : ℕ → ℕ), ComputableIn {A.oracle} t ∧
      (∀ x, k x ≤ (((List.range (b x + 1)).map
        (A.indicator (1 : ℕ → ℕ))).filter (· == 0)).length) ∧
      (∀ x s, t x ≤ s → ∀ z < b x + 1, z ∈ A_stage s ↔ z ∈ A) := by
  classical
  have hvals : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦
      (List.range p.2).map (A.indicator (1 : ℕ → ℕ))) :=
    ComputableIn₂.list_range_map (f := fun (_ : ℕ) (z : ℕ) ↦ A.indicator (1 : ℕ → ℕ) z)
      (A.computableIn_indicator.comp ComputableIn.snd)
  have hzero_len : Primrec fun l : List ℕ ↦ (l.filter (· == 0)).length :=
    Primrec.list_length.comp
      ((Primrec.eq.comp (Primrec.beq.comp Primrec.fst (Primrec.const 0))
        (Primrec.const true)).primrecRel.listFilter.comp Primrec.id Primrec.id)
  let pB : ℕ → ℕ → Bool := fun x b₀ ↦
    decide (k x ≤ (((List.range (b₀ + 1)).map
      (A.indicator (1 : ℕ → ℕ))).filter (· == 0)).length)
  have hpB_comp : ComputableIn {A.oracle} (fun u : ℕ × ℕ ↦ pB u.1 u.2) := by
    have hcnt := hzero_len.computableIn.comp (hvals.comp (ComputableIn.fst.pair
      (Primrec.succ.computableIn.comp ComputableIn.snd)))
    exact Primrec.nat_le.decide.computableIn.comp
      ((hk_comp.computableIn.comp ComputableIn.fst).pair hcnt)
  have hpB_ex : ∀ x, ∃ b₀, pB x b₀ = true := fun x ↦ exists_prefix_compl_count_ge hAc_inf (k x)
  let b : ℕ → ℕ := fun x ↦ Nat.find (hpB_ex x)
  have hb_comp : ComputableIn {A.oracle} b := computableIn_find hpB_comp hpB_ex
  have hstage_ind : Computable fun p : ℕ × ℕ ↦
      (A_stage p.1 : Set ℕ).indicator (1 : ℕ → ℕ) p.2 :=
    (Primrec.indicator_equivBitIndices.to_comp.comp
      (hcode.comp Computable.fst) Computable.snd).of_eq fun _ ↦ by simp
  have hstage_vals : ComputableIn {A.oracle} (fun p : ℕ × ℕ ↦
      (List.range p.2).map ((A_stage p.1 : Set ℕ).indicator (1 : ℕ → ℕ))) :=
    ComputableIn₂.list_range_map (f := fun (s z : ℕ) ↦ (A_stage s : Set ℕ).indicator (1 : ℕ → ℕ) z)
      hstage_ind.computableIn
  let pT : ℕ → ℕ → Bool := fun x t₀ ↦
    decide ((List.range (b x + 1)).map ((A_stage t₀ : Set ℕ).indicator (1 : ℕ → ℕ)) =
      (List.range (b x + 1)).map (A.indicator (1 : ℕ → ℕ)))
  have hpT_comp : ComputableIn {A.oracle} (fun u : ℕ × ℕ ↦ pT u.1 u.2) := by
    have hb1 : ComputableIn {A.oracle} (fun u : ℕ × ℕ ↦ b u.1 + 1) :=
      Primrec.succ.computableIn.comp (hb_comp.comp ComputableIn.fst)
    exact Primrec.eq.decide.computableIn.comp
      ((hstage_vals.comp (ComputableIn.snd.pair hb1)).pair
        (hvals.comp (ComputableIn.fst.pair hb1)))
  have hpT_ex : ∀ x, ∃ t₀, pT x t₀ = true := by
    intro x
    obtain ⟨t₀, ht₀⟩ := TauCeti.Enumeration.finite_prefix_stabilizes hmono (b x + 1)
    refine ⟨t₀, decide_eq_true_eq.mpr (List.map_congr_left fun z hz ↦ ?_)⟩
    have hmem : z ∈ A_stage t₀ ↔ z ∈ A := hlimA ▸ ht₀ t₀ le_rfl z (List.mem_range.mp hz)
    by_cases hzA : z ∈ A <;> simp [hzA, hmem]
  let t : ℕ → ℕ := fun x ↦ Nat.find (hpT_ex x)
  refine ⟨b, t, computableIn_find hpT_comp hpT_ex,
    fun x ↦ decide_eq_true_eq.mp (Nat.find_spec (hpB_ex x)), fun x s hts z hz ↦ ?_⟩
  refine ⟨fun hzs ↦ hlimA ▸ TauCeti.Enumeration.subset_stageLimit A_stage s hzs, fun hzA ↦ ?_⟩
  have ht_spec := decide_eq_true_eq.mp (Nat.find_spec (hpT_ex x))
  have hind_eq : (A_stage (t x) : Set ℕ).indicator (1 : ℕ → ℕ) z = A.indicator 1 z := by
    simpa [List.getElem?_range hz] using congrArg (fun l ↦ l[z]?) ht_spec
  exact hmono hts (by by_contra hnot; simp [hnot, hzA] at hind_eq)

/-- **Martin's completeness theorem (reduction direction).** Every effectively simple set `A`
computes the halting set `(∅ : Set ℕ).jump`. -/
theorem EffectivelySimple.jump_empty_turingReducible {A : Set ℕ} (hA : A.EffectivelySimple) :
    TuringReducible (∅ : Set ℕ).jump.oracle A.oracle := by
  classical
  obtain ⟨A_stage, hmono, -, hcode, hlimA⟩ :=
    TauCeti.Enumeration.rePred_iff_exists_stages.mp hA.rePred
  obtain ⟨hAc_inf, g, hg_comp, hg_bound⟩ := effectivelyImmune_iff.mp hA.effectivelyImmune_compl
  let F : ℕ → Nat.Partrec.Code → ℕ →. ℕ := fun x self y ↦
    (Nat.rfind fun s ↦ Part.some (haltEmpty s x)).bind fun s ↦
      (Part.assert (y ∈ pickOutside (Finset.equivBitIndices.symm (A_stage s))
        (g (encode self) + 1)) fun _ ↦ Part.some ()).map fun _ ↦ 0
  have hF_rfind : Partrec fun p : (ℕ × Nat.Partrec.Code) × ℕ ↦
      Nat.rfind fun s ↦ Part.some (haltEmpty s p.1.1) :=
    Partrec.rfind (primrec₂_haltEmpty.comp Primrec.snd
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp.partrec
  have hF_mem : ComputablePred fun q : (((ℕ × Nat.Partrec.Code) × ℕ) × ℕ) ↦
      q.1.2 ∈ pickOutside (Finset.equivBitIndices.symm (A_stage q.2))
        (g (encode q.1.1.2) + 1) := by
    have hm : Computable fun q : (((ℕ × Nat.Partrec.Code) × ℕ) × ℕ) ↦
        Finset.equivBitIndices.symm (A_stage q.2) := hcode.comp Computable.snd
    have hk : Computable fun q : (((ℕ × Nat.Partrec.Code) × ℕ) × ℕ) ↦
        g (encode q.1.1.2) + 1 :=
      Primrec.succ.to_comp.comp (hg_comp.comp (Computable.encode.comp
        (Computable.snd.comp (Computable.fst.comp Computable.fst))))
    have hL : Computable fun q : (((ℕ × Nat.Partrec.Code) × ℕ) × ℕ) ↦
        pickOutside (Finset.equivBitIndices.symm (A_stage q.2)) (g (encode q.1.1.2) + 1) :=
      primrec₂_pickOutside.to_comp.comp hm hk
    have hmem_rel : ComputablePred fun p : List ℕ × ℕ ↦ p.2 ∈ p.1 :=
      (Primrec.eq.exists_mem_list.comp Primrec.fst Primrec.snd).computablePred.of_eq
        fun _ ↦ ⟨fun ⟨_, hy, heq⟩ ↦ heq ▸ hy, fun hy ↦ ⟨_, hy, rfl⟩⟩
    exact (hmem_rel.decide.comp (hL.pair (Computable.snd.comp Computable.fst))).computablePred.of_eq
      fun _ ↦ by simp
  have hF_part : Partrec fun p : (ℕ × Nat.Partrec.Code) × ℕ ↦ F p.1.1 p.1.2 p.2 :=
    (Partrec.bind hF_rfind (hF_mem.to_re.map (Computable.const 0).to₂).to₂).of_eq fun _ ↦ rfl
  obtain ⟨d, hd_prim, hd_eval⟩ := Nat.Partrec.Code.exists_primrec_eval_eq (F := F) hF_part
  let k : ℕ → ℕ := fun x ↦ g (encode (d x)) + 1
  have hk_comp : Computable k :=
    Primrec.succ.to_comp.comp (hg_comp.comp (Computable.encode.comp hd_prim.to_comp))
  obtain ⟨b, t, ht_comp, hb_spec, hagrees⟩ :=
    exists_stabilization_stage_fn hmono hcode hlimA hAc_inf hk_comp
  have hjump_iff : ∀ x, x ∈ (∅ : Set ℕ).jump ↔ haltEmpty (t x) x = true := by
    intro x
    rw [mem_jump_empty_iff_exists_haltEmpty]
    refine ⟨fun hex ↦ ?_, fun h ↦ ⟨t x, h⟩⟩
    let s₀ := Nat.find hex
    have hs₀ : haltEmpty s₀ x = true := Nat.find_spec hex
    suffices hle : s₀ ≤ t x from haltEmpty_mono hle hs₀
    by_contra hgt
    have hts : t x ≤ s₀ := Nat.le_of_lt (Nat.lt_of_not_ge hgt)
    let m₀ := Finset.equivBitIndices.symm (A_stage s₀)
    have hm₀_bit : ∀ z < b x + 1, (!m₀.testBit z) = (A.indicator (1 : ℕ → ℕ) z == 0) := by
      intro z hz
      have hbit : m₀.testBit z = decide (z ∈ A_stage s₀) := by
        simp [m₀, Finset.equivBitIndices_symm_apply]
      rw [hbit, Bool.eq_iff_iff]
      by_cases hzA : z ∈ A <;> simp [hzA, hagrees x s₀ hts z hz]
    have hcnt_m₀ : k x ≤ ((List.range (b x + 1)).filter fun z ↦ !m₀.testBit z).length := by
      have hb_x := hb_spec x
      rw [List.filter_map, List.length_map] at hb_x
      exact hb_x.trans_eq (congrArg List.length
        (List.filter_congr fun z hz ↦ (hm₀_bit z (List.mem_range.mp hz)).symm))
    have hdom_eq : {y | ((ofNat Nat.Partrec.Code (encode (d x))).eval y).Dom} =
        ((pickOutside m₀ (k x)).toFinset : Set ℕ) := by
      ext y
      rw [ofNat_encode, mem_ofPred_eq, hd_eval]
      let hpred : ℕ →. Bool := fun s ↦ Part.some (haltEmpty s x)
      have hrf_eq : Nat.rfind hpred = Part.some s₀ :=
        Part.eq_some_iff.mpr (Nat.mem_rfind.mpr
          ⟨Part.mem_some_iff.mpr hs₀.symm, fun {m} hm ↦
            Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hm)).symm⟩)
      simp [F, hpred, hrf_eq, m₀, k, Part.assert]
    have hsub_compl : {y | ((ofNat Nat.Partrec.Code (encode (d x))).eval y).Dom} ⊆ Aᶜ := by
      rw [hdom_eq]
      intro y hy
      rw [Finset.mem_coe, List.mem_toFinset] at hy
      have hAs₀ : y ∉ A_stage s₀ := by
        intro hmem
        have : m₀.testBit y = true := by
          simp [m₀, Finset.equivBitIndices_symm_apply, hmem]
        rw [mem_pickOutside_testBit_false hy] at this; cases this
      exact mt (hagrees x s₀ hts y (mem_pickOutside_lt_of_count_ge hcnt_m₀ hy)).mpr hAs₀
    have hle_g := (hg_bound (encode (d x)) hsub_compl).2
    rw [hdom_eq, ncard_toFinset_pickOutside] at hle_g
    dsimp only [k] at hle_g
    omega
  rw [turingReducible_iff_computableIn_indicator]
  have hdec : ComputableIn {A.oracle} (fun x ↦ bif haltEmpty (t x) x then (1 : ℕ) else 0) :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
      (primrec₂_haltEmpty.computableIn.comp (ht_comp.pair ComputableIn.id))
  refine RecursiveIn.of_eq hdec fun x ↦ congrArg Part.some ?_
  by_cases hx : x ∈ (∅ : Set ℕ).jump
  · simp [hx, (hjump_iff x).mp hx]
  · simp [hx, Bool.eq_false_iff.mpr (mt (hjump_iff x).mpr hx)]

/-- **Martin's completeness theorem.** Every effectively simple set `A` has Turing degree equal
to the halting degree `(∅ : Set ℕ).jump`. -/
theorem EffectivelySimple.turingEquivalent_jump_empty {A : Set ℕ} (hA : A.EffectivelySimple) :
    TuringEquivalent A.oracle (∅ : Set ℕ).jump.oracle :=
  ⟨turingReducible_jump_of_rePred (∅ : Set ℕ) hA.rePred, hA.jump_empty_turingReducible⟩

/-- No low set of natural numbers is effectively simple. -/
theorem Low.not_effectivelySimple {A : Set ℕ} (hlow : A.Low) : ¬A.EffectivelySimple :=
  fun h ↦ hlow.not_jump_empty_turingReducible h.jump_empty_turingReducible

end MartinsCompleteness

end Set

namespace TauCeti

/-- Soare's finite-injury low simple set is not effectively simple. -/
theorem not_effectivelySimple_lowSimpleSet : ¬lowSimpleSet.EffectivelySimple :=
  low_lowSimpleSet.not_effectivelySimple

/-- The complement of Soare's finite-injury low simple set is not effectively immune. -/
theorem not_effectivelyImmune_compl_lowSimpleSet : ¬lowSimpleSetᶜ.EffectivelyImmune :=
  fun h ↦ not_effectivelySimple_lowSimpleSet ⟨simple_lowSimpleSet.rePred, h⟩

end TauCeti

namespace Set

/-- **Separation of simple and effectively simple sets.** There exists a simple set of natural
numbers that is not effectively simple. -/
theorem exists_simple_and_not_effectivelySimple :
    ∃ A : Set ℕ, A.Simple ∧ ¬A.EffectivelySimple :=
  ⟨TauCeti.lowSimpleSet, TauCeti.simple_lowSimpleSet, TauCeti.not_effectivelySimple_lowSimpleSet⟩

/-- **Separation of immune and effectively immune sets.** There exists an immune set of natural
numbers that is not effectively immune. -/
theorem exists_immune_and_not_effectivelyImmune :
    ∃ X : Set ℕ, X.Immune ∧ ¬X.EffectivelyImmune :=
  ⟨TauCeti.lowSimpleSetᶜ, TauCeti.simple_lowSimpleSet.immune_compl,
    TauCeti.not_effectivelyImmune_compl_lowSimpleSet⟩

end Set
