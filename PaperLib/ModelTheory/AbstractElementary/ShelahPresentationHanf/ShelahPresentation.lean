module

public import PaperLib.ModelTheory.AbstractElementary.Universality
public import Mathlib.ModelTheory.DirectLimit

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Encodable.Basic
import Mathlib.ModelTheory.Complexity
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Substructures
import TauCeti.ModelTheory.Substructures
import TauCeti.ModelTheory.Substructures.Cardinality

/-!
# Directed Unions and Shelah's Presentation Theorem for AECs

Formalizes:
1. Tarski–Vaught directed unions and smoothness for Abstract Elementary Classes (`HasDirectedUnion`,
   `IsAEC.hasDirectedUnion`), together with closure under linearly ordered direct limits
   (`IsAEC.hasDirectLimit`, `IsAEC.isStrongEmb_directLimit_lift`).
2. First-order and quantifier-free type omission (`OmitsFirstOrderType`, `OmitsTypeFamily`,
   `OmitsQFTypeFamily`) with full definitional/characterization APIs and witnesses.
3. Shelah's Presentation Theorem (`aecPresentation_reductOmittingTypes`), realizing every AEC
   $\mathfrak{k}$ with Löwenheim–Skolem–Tarski number
   $\mathrm{ls} \ge \max(\aleph_0, |\mathcal{L}|)$ and nonempty members as
   $\mathrm{PC}(T_1, \Gamma, \mathcal{L})$ with $|T_1| \le \mathrm{ls}$ and
   $|\Gamma| \le 2^{\mathrm{ls}}$ quantifier-free types.

All results are proved under standard Lean axioms.
-/

public section

open Cardinal FirstOrder Order Set

namespace ModelTheory.AECHanfRadoSelection

open FirstOrder.Language PaperLib.FirstOrder.Language PaperLib.FirstOrder.Language.StructureClass

universe u v w w'

/-! ### 1. Directed Unions, Smoothness, and Direct Limits for AECs -/

section DirectedUnions

variable {L : Language.{u, v}}

/-- Tarski–Vaught directed-union and smoothness property for $\mathfrak{k}$ on nonempty directed
monotone families $S : D \to \mathcal{L}\text{-}\mathrm{Substructure}\,N$. -/
def HasDirectedUnion (𝔨 : StructureClass.{u, v, w} L) : Prop :=
  (∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
      {S : D → L.Substructure N} (hmono : Monotone S), (∀ d, 𝔨.Mem (S d)) →
      (∀ ⦃d₁ d₂⦄ (hle : d₁ ≤ d₂), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hle))) →
      𝔨.Mem ↥(⨆ d, S d) ∧ ∀ d, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S d))) ∧
  (∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
      {S : D → L.Substructure N}, Monotone S →
      𝔨.Mem N → (∀ d, 𝔨.StrongSub (S d)) → 𝔨.StrongSub (⨆ d, S d))

/-- Definitional unfolding of `HasDirectedUnion`. -/
theorem hasDirectedUnion_def (𝔨 : StructureClass.{u, v, w} L) : HasDirectedUnion 𝔨 =
    ((∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
        {S : D → L.Substructure N} (hmono : Monotone S), (∀ d, 𝔨.Mem (S d)) →
        (∀ ⦃d₁ d₂⦄ (hle : d₁ ≤ d₂), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hle))) →
        𝔨.Mem ↥(⨆ d, S d) ∧ ∀ d, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S d))) ∧
    (∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
        {S : D → L.Substructure N}, Monotone S →
        𝔨.Mem N → (∀ d, 𝔨.StrongSub (S d)) → 𝔨.StrongSub (⨆ d, S d))) := by rfl

/-- Equivalence characterization of `HasDirectedUnion`. -/
@[simp, grind =]
theorem hasDirectedUnion_iff (𝔨 : StructureClass.{u, v, w} L) : HasDirectedUnion 𝔨 ↔
    (∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
        {S : D → L.Substructure N} (hmono : Monotone S), (∀ d, 𝔨.Mem (S d)) →
        (∀ ⦃d₁ d₂⦄ (hle : d₁ ≤ d₂), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hle))) →
        𝔨.Mem ↥(⨆ d, S d) ∧ ∀ d, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S d))) ∧
    (∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
        {S : D → L.Substructure N}, Monotone S →
        𝔨.Mem N → (∀ d, 𝔨.StrongSub (S d)) → 𝔨.StrongSub (⨆ d, S d)) := by rfl

private def substructureEqEquiv {N : Type w} [L.Structure N] {S₁ S₂ : L.Substructure N}
    (h : S₁ = S₂) : S₁ ≃[L] S₂ :=
  ⟨⟨Substructure.inclusion h.le, Substructure.inclusion h.symm.le,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

private lemma finite_directed_iSup_eq {N : Type w} [L.Structure N] {D : Type w} [Preorder D]
    [IsDirectedOrder D] [Nonempty D] (S : D → L.Substructure N) (hmono : Monotone S)
    (hfin : #D < ℵ₀) : ∃ d₀ : D, (⨆ d, S d) = S d₀ ∧ ∀ d, d ≤ d₀ := by
  classical
  have := Cardinal.lt_aleph0_iff_finite.mp hfin; let _ := Fintype.ofFinite D
  have hub : ∀ s : Finset D, ∃ d₀ : D, ∀ d ∈ s, d ≤ d₀ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨Classical.arbitrary D, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | insert a s _ ih =>
      obtain ⟨d₀, hd₀⟩ := ih; obtain ⟨d₁, ha, hd⟩ := directed_of (· ≤ ·) a d₀
      exact ⟨d₁, fun d hm ↦ (Finset.mem_insert.mp hm).elim (· ▸ ha) fun h ↦ (hd₀ d h).trans hd⟩
  obtain ⟨d₀, hd₀⟩ := hub Finset.univ
  exact ⟨d₀, le_antisymm (iSup_le fun d ↦ hmono (hd₀ d (Finset.mem_univ d))) (le_iSup S d₀),
    fun d ↦ hd₀ d (Finset.mem_univ d)⟩

private inductive BinOpFn : ℕ → Type | op : BinOpFn 2

private abbrev binOpLang : Language.{0, 0} := ⟨BinOpFn, fun _ ↦ PEmpty⟩

private lemma cofinal_chain_of_countable {D : Type w} [Preorder D] [IsDirectedOrder D]
    [Nonempty D] [Countable D] {N : Type w} [L.Structure N] (S : D → L.Substructure N)
    (hmono : Monotone S) : ∃ u : ULift.{w} ℕ → D,
      Monotone u ∧ (⨆ n, S (u n)) = ⨆ d, S d ∧ ∀ d : D, ∃ n, d ≤ u n := by
  obtain ⟨enum, henum⟩ := _root_.exists_surjective_nat D
  let u : ℕ → D := Nat.rec (enum 0) fun n p ↦ (directed_of (· ≤ ·) p (enum (n + 1))).choose
  have hu (n) := (directed_of (· ≤ ·) (u n) (enum (n + 1))).choose_spec
  have hm : Monotone (fun n : ULift.{w} ℕ ↦ u n.down) :=
    fun _ _ h ↦ monotone_nat_of_le_succ (fun n ↦ (hu n).1) h
  have hc : ∀ d : D, ∃ n : ULift.{w} ℕ, d ≤ u n.down := fun d ↦ by
    obtain ⟨n, rfl⟩ := henum d; rcases n with _ | n
    exacts [⟨ULift.up 0, le_rfl⟩, ⟨ULift.up (n + 1), (hu n).2⟩]
  exact ⟨fun n ↦ u n.down, hm, le_antisymm (iSup_le fun n ↦ le_iSup S _)
    (iSup_le fun d ↦ let ⟨n, hn⟩ := hc d; (hmono hn).trans (le_iSup (fun m ↦ S (u m.down)) n)), hc⟩

private lemma strongSub_iSup_of_eq (𝔨 : StructureClass.{u, v, w} L) {N : Type w} [L.Structure N]
    {S₁ S₂ : L.Substructure N} (heq : S₁ = S₂) (hS₁ : 𝔨.Mem S₁) (hS₂ : 𝔨.StrongSub S₂)
    (hN : 𝔨.Mem N) : 𝔨.StrongSub S₁ :=
  ⟨hS₁, (show S₂.subtype.comp (substructureEqEquiv heq).toEmbedding = S₁.subtype by ext; rfl) ▸
    𝔨.isStrongEmb_comp hS₁ hS₂.1 hN (𝔨.isStrongEmb_equiv hS₁ _) hS₂.2⟩

private lemma strongEmb_iSup_transfer (𝔨 : StructureClass.{u, v, w} L) {N : Type w} [L.Structure N]
    {ι D : Type w} {T : ι → L.Substructure N} {S : D → L.Substructure N}
    (hsup : (⨆ i, T i) = ⨆ d, S d) (hmem_Ti : ∀ i, 𝔨.Mem (T i)) (hmem_T : 𝔨.Mem ↥(⨆ i, T i))
    (hstr_T : ∀ i, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup T i))) (hmem : ∀ d, 𝔨.Mem (S d))
    (hcov : ∀ d, ∃ i, ∃ hle : S d ≤ T i, 𝔨.IsStrongEmb (Substructure.inclusion hle)) :
    𝔨.Mem ↥(⨆ d, S d) ∧ ∀ d, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S d)) := by
  let e := substructureEqEquiv hsup; have hmem_sup := 𝔨.mem_of_equiv hmem_T e
  refine ⟨hmem_sup, fun d ↦ ?_⟩; obtain ⟨i, hle, hdi⟩ := hcov d
  exact (show e.toEmbedding.comp ((Substructure.inclusion (le_iSup T i)).comp
      (Substructure.inclusion hle)) = Substructure.inclusion (le_iSup S d) by ext; rfl) ▸
    𝔨.isStrongEmb_comp (hmem d) hmem_T hmem_sup (𝔨.isStrongEmb_comp (hmem d) (hmem_Ti i)
      hmem_T hdi (hstr_T i)) (𝔨.isStrongEmb_equiv hmem_T e)

private lemma exists_directed_exhaustion {D : Type w} [Preorder D] [IsDirectedOrder D]
    [Nonempty D] (hD_gt : ℵ₀ < #D) : ∃ (ι : Type w) (_ : LinearOrder ι) (_ : Nonempty ι)
      (A : ι → Set D), Monotone A ∧
        (∀ α, (A α).Nonempty ∧ IsDirectedOrder ↥(A α) ∧ #(A α) < #D) ∧ ∀ d : D, ∃ α, d ∈ A α := by
  let ι : Type w := (#D).ord.ToType; have hι : #ι = #D := by simp [ι]
  obtain ⟨eι⟩ := Cardinal.eq.mp hι; let ub (x y : D) := (directed_of (· ≤ ·) x y).choose
  let _ : binOpLang.Structure D := ⟨fun {_} f x ↦ match f with | .op => ub (x 0) (x 1),
    fun r _ ↦ r.elim⟩
  let A : ι → Set D := fun α ↦ Substructure.closure binOpLang (eι '' Set.Iic α)
  refine ⟨ι, inferInstance, Cardinal.mk_ne_zero_iff.mp (hι ▸ Cardinal.mk_ne_zero D), A,
    fun _ _ h ↦ Substructure.closure_mono (Set.image_mono (Set.Iic_subset_Iic.mpr h)),
    fun α ↦ ⟨⟨eι α, Substructure.subset_closure ⟨α, Set.mem_Iic.mpr le_rfl, rfl⟩⟩,
      ⟨fun x y ↦ ⟨⟨ub x.1 y.1, (Substructure.closure _ _).fun_mem BinOpFn.op ![x.1, y.1]
        (Fin.forall_fin_two.mpr ⟨x.2, y.2⟩)⟩, (directed_of (· ≤ ·) x.1 y.1).choose_spec⟩⟩, ?_⟩,
    fun d ↦ ⟨eι.symm d, Substructure.subset_closure
      ⟨eι.symm d, Set.mem_Iic.mpr le_rfl, eι.apply_symm_apply d⟩⟩⟩
  have hIic : #(Set.Iic α) < #D := by
    rw [← Set.Iio_union_right]; refine (Cardinal.mk_union_le _ _).trans_lt ?_
    rw [Cardinal.mk_singleton]; exact Cardinal.add_lt_of_lt hD_gt.le
      ((Cardinal.mk_Iio_lt α (by simp [ι])).trans_eq hι) (Cardinal.one_lt_aleph0.trans hD_gt)
  have : Unique (Σ n, binOpLang.Functions n) := ⟨⟨⟨2, .op⟩⟩, fun ⟨_, .op⟩ ↦ rfl⟩
  have hF : Cardinal.lift.{w} #(Σ n, binOpLang.Functions n) ≤ max ℵ₀ #(Set.Iic α) := by
    rw [Cardinal.mk_eq_one (Σ n, binOpLang.Functions n), Cardinal.lift_one]
    exact Cardinal.one_le_aleph0.trans (le_max_left _ _)
  have hS : Cardinal.lift.{0} #(eι '' Set.Iic α) ≤ max ℵ₀ #(Set.Iic α) := by
    rw [Cardinal.lift_id']; exact Cardinal.mk_image_le.trans (le_max_right _ _)
  have hcl := Substructure.lift_mk_closure_le (L := binOpLang) (M := D)
    (κ := max ℵ₀ #(Set.Iic α)) (le_max_left _ _) hF hS
  rw [Cardinal.lift_id'] at hcl; exact hcl.trans_lt (max_lt hD_gt hIic)

private lemma hasDirectedUnion_of_card_le (𝔨 : StructureClass.{u, v, w} L)
    (hcoh : 𝔨.HasCoherence) (hchain : 𝔨.HasChainUnion) : ∀ κ : Cardinal.{w},
      (∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
          {S : D → L.Substructure N} (hmono : Monotone S), #D ≤ κ → (∀ d, 𝔨.Mem (S d)) →
          (∀ ⦃d₁ d₂⦄ (hle : d₁ ≤ d₂), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hle))) →
          𝔨.Mem ↥(⨆ d, S d) ∧ ∀ d, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S d))) ∧
      (∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D] [Nonempty D]
          {S : D → L.Substructure N}, Monotone S → #D ≤ κ →
          𝔨.Mem N → (∀ d, 𝔨.StrongSub (S d)) → 𝔨.StrongSub (⨆ d, S d)) := by
  intro κ; induction κ using WellFoundedLT.induction with
  | ind θ ih =>
    have h1 : ∀ {N : Type w} [L.Structure N] {D : Type w} [Preorder D] [IsDirectedOrder D]
        [Nonempty D] {S : D → L.Substructure N} (hmono : Monotone S), #D ≤ θ →
        (∀ d, 𝔨.Mem (S d)) →
        (∀ ⦃d₁ d₂⦄ (hle : d₁ ≤ d₂), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hle))) →
        𝔨.Mem ↥(⨆ d, S d) ∧ ∀ d, 𝔨.IsStrongEmb (Substructure.inclusion (le_iSup S d)) := by
      intro N _ D _ _ _ S hmono hD hmem hstr; by_cases hfin : #D < ℵ₀
      · obtain ⟨d₀, hsup, hd⟩ := finite_directed_iSup_eq S hmono hfin
        let e := substructureEqEquiv hsup; have hm := 𝔨.mem_of_equiv (hmem d₀) e.symm
        exact ⟨hm, fun d ↦ (show e.symm.toEmbedding.comp (Substructure.inclusion (hmono (hd d))) =
            Substructure.inclusion (le_iSup S d) by ext; rfl) ▸ 𝔨.isStrongEmb_comp (hmem d)
          (hmem d₀) hm (hstr (hd d)) (𝔨.isStrongEmb_equiv (hmem d₀) e.symm)⟩
      · push Not at hfin; by_cases hcnt : #D = ℵ₀
        · have : Countable D := Cardinal.mk_le_aleph0_iff.mp hcnt.le
          obtain ⟨u, hu, hsup, hc⟩ := cofinal_chain_of_countable S hmono
          obtain ⟨hT, hTs⟩ := hchain.1 (ι := ULift.{w} ℕ) (S := fun n ↦ S (u n))
            (fun _ _ h ↦ hmono (hu h)) (fun n ↦ hmem (u n)) fun _ _ h ↦ hstr (hu h)
          exact strongEmb_iSup_transfer 𝔨 hsup (fun n ↦ hmem (u n)) hT hTs hmem fun d ↦
            let ⟨n, hn⟩ := hc d; ⟨n, hmono hn, hstr hn⟩
        · obtain ⟨ι, _, _, A, hA_m, hA_p, hA_c⟩ :=
            exists_directed_exhaustion (lt_of_le_of_ne hfin (Ne.symm hcnt))
          let T : ι → L.Substructure N := fun α ↦ ⨆ a : ↥(A α), S a.1
          have hT_m : Monotone T := fun _ _ h ↦
            iSup_le fun a ↦ le_iSup (fun b : ↥(A _) ↦ S b.1) ⟨a.1, hA_m h a.2⟩
          have hT_IH (α : ι) : 𝔨.Mem (T α) ∧ ∀ a : ↥(A α),
              𝔨.IsStrongEmb (Substructure.inclusion (le_iSup (fun b : ↥(A α) ↦ S b.1) a)) :=
            have := (hA_p α).1.to_subtype; have := (hA_p α).2.1
            (ih #(A α) ((hA_p α).2.2.trans_le hD)).1 (fun _ _ h ↦ hmono h) le_rfl
              (fun a ↦ hmem a.1) fun _ _ h ↦ hstr h
          have hT_s : ∀ ⦃α β : ι⦄ (hαβ : α ≤ β),
              𝔨.IsStrongEmb (Substructure.inclusion (hT_m hαβ)) := fun α β hαβ ↦ by
            have := (hA_p α).1.to_subtype; have := (hA_p α).2.1
            let S' : ↥(A α) → L.Substructure (T β) := fun a ↦ (S a.1).comap (T β).subtype.toHom
            have hS'_s (a : ↥(A α)) : 𝔨.StrongSub (S' a) := by
              let a' : ↥(A β) := ⟨a.1, hA_m hαβ a.2⟩
              have hle : S a.1 ≤ T β := le_iSup (fun b : ↥(A β) ↦ S b.1) a'
              let eqv : S' a ≃[L] S a.1 := ⟨⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩,
                fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
              have hm := 𝔨.mem_of_equiv (hmem a.1) eqv.symm
              exact ⟨hm, (show (Substructure.inclusion hle).comp eqv.toEmbedding = (S' a).subtype
                  by ext; rfl) ▸ 𝔨.isStrongEmb_comp hm (hmem a') (hT_IH β).1
                  (𝔨.isStrongEmb_equiv hm eqv) ((hT_IH β).2 a')⟩
            have hsup' := (ih #(A α) ((hA_p α).2.2.trans_le hD)).2 (S := S')
              (fun _ _ h _ hx ↦ hmono h hx) le_rfl (hT_IH β).1 hS'_s
            have hmap : (⨆ a : ↥(A α), S' a).map (T β).subtype.toHom = T α := le_antisymm
              (Substructure.map_le_iff_le_comap.mpr (iSup_le fun a _ hx ↦ le_iSup
                (fun b : ↥(A α) ↦ S b.1) a hx)) (iSup_le fun a x hx ↦ ⟨⟨x, le_iSup
                (fun b : ↥(A β) ↦ S b.1) ⟨a.1, hA_m hαβ a.2⟩ hx⟩, le_iSup S' a hx, rfl⟩)
            let eqvS : ↥(⨆ a : ↥(A α), S' a) ≃[L] T α :=
              ⟨⟨fun x ↦ ⟨x.1.1, hmap ▸ ⟨x.1, x.2, rfl⟩⟩, fun x ↦ ⟨⟨x.1, hT_m hαβ x.2⟩, by
                rcases (hmap.symm ▸ x.2 : x.1 ∈ (⨆ a : ↥(A α), S' a).map (T β).subtype.toHom)
                  with ⟨y, hy, hyx⟩; rwa [← (Subtype.ext hyx : y = ⟨x.1, hT_m hαβ x.2⟩)]⟩,
                fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩
            exact (show (⨆ a : ↥(A α), S' a).subtype.comp eqvS.symm.toEmbedding =
                Substructure.inclusion (hT_m hαβ) by ext; rfl) ▸ 𝔨.isStrongEmb_comp
                  (hT_IH α).1 hsup'.1 (hT_IH β).1 (𝔨.isStrongEmb_equiv (hT_IH α).1 eqvS.symm)
                  hsup'.2
          obtain ⟨hlim, hsl⟩ := hchain.1 hT_m (fun α ↦ (hT_IH α).1) hT_s
          have hsup : (⨆ α : ι, T α) = ⨆ d : D, S d := le_antisymm
            (iSup_le fun _ ↦ iSup_le fun a ↦ le_iSup S a.1) (iSup_le fun d ↦
              let ⟨α, hα⟩ := hA_c d; (le_iSup (fun a : ↥(A α) ↦ S a.1) ⟨d, hα⟩).trans (le_iSup T α))
          exact strongEmb_iSup_transfer 𝔨 hsup (fun α ↦ (hT_IH α).1) hlim hsl hmem fun d ↦
            let ⟨α, hd⟩ := hA_c d
            ⟨α, le_iSup (fun b : ↥(A α) ↦ S b.1) ⟨d, hd⟩, (hT_IH α).2 ⟨d, hd⟩⟩
    refine ⟨h1, fun {N} _ {D} _ _ _ S hmono hD hN hstrong ↦ ?_⟩
    obtain ⟨hmem_sup, -⟩ := h1 hmono hD (fun d ↦ (hstrong d).1)
      fun _ _ hle ↦ hcoh hN (hmono hle) (hstrong _) (hstrong _)
    have hex : ∃ S₀ : L.Substructure N, 𝔨.StrongSub S₀ ∧ S₀ = ⨆ d, S d := by
      by_cases hfin : #D < ℵ₀
      · obtain ⟨d₀, hsup, -⟩ := finite_directed_iSup_eq S hmono hfin
        exact ⟨S d₀, hstrong d₀, hsup.symm⟩
      · push Not at hfin; by_cases hcnt : #D = ℵ₀
        · have : Countable D := Cardinal.mk_le_aleph0_iff.mp hcnt.le
          obtain ⟨u, hu, hsup, -⟩ := cofinal_chain_of_countable S hmono
          exact ⟨_, hchain.2 (ι := ULift.{w} ℕ) (fun _ _ h ↦ hmono (hu h)) hN
            fun n ↦ hstrong (u n), hsup⟩
        · obtain ⟨ι, _, _, A, hA_m, hA_p, hA_c⟩ :=
            exists_directed_exhaustion (lt_of_le_of_ne hfin (Ne.symm hcnt))
          let T : ι → L.Substructure N := fun α ↦ ⨆ a : ↥(A α), S a.1
          have hT_s (α : ι) : 𝔨.StrongSub (T α) := have := (hA_p α).1.to_subtype
            have := (hA_p α).2.1; (ih #(A α) ((hA_p α).2.2.trans_le hD)).2
              (S := fun a : ↥(A α) ↦ S a.1) (fun _ _ h ↦ hmono h) le_rfl hN fun a ↦ hstrong a.1
          exact ⟨_, hchain.2 (fun _ _ h ↦ iSup_le fun a ↦
              le_iSup (fun b : ↥(A _) ↦ S b.1) ⟨a.1, hA_m h a.2⟩) hN hT_s,
            le_antisymm (iSup_le fun _ ↦ iSup_le fun a ↦ le_iSup S a.1) (iSup_le fun d ↦ by
              obtain ⟨α, hα⟩ := hA_c d
              exact (le_iSup (fun a : ↥(A α) ↦ S a.1) ⟨d, hα⟩).trans (le_iSup T α))⟩
    obtain ⟨S₀, hS₀, heq⟩ := hex; exact strongSub_iSup_of_eq 𝔨 heq.symm hmem_sup hS₀ hN

/-- **Shelah's Directed-Union and Smoothness Theorem for AECs**: every Abstract Elementary Class
satisfies `HasDirectedUnion`. -/
theorem IsAEC.hasDirectedUnion {𝔨 : StructureClass.{u, v, w} L} {ls : Cardinal.{w}}
    (h : 𝔨.IsAEC ls) : HasDirectedUnion 𝔨 :=
  let hall := hasDirectedUnion_of_card_le 𝔨 h.hasCoherence h.hasChainUnion
  ⟨fun {_ _ D} _ _ _ _ hmono hmem hstr ↦ (hall #D).1 hmono le_rfl hmem hstr,
   fun {_ _ D} _ _ _ _ hmono hN hstr ↦ (hall #D).2 hmono le_rfl hN hstr⟩

/-- Every AEC is closed under `Language.DirectLimit` of linearly ordered systems of strong
embeddings, and the canonical maps `Language.DirectLimit.of` are strong embeddings. -/
theorem IsAEC.hasDirectLimit {𝔨 : StructureClass.{u, v, w} L} {ls : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) {ι : Type w} [LinearOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)]
    {f : ∀ i j, i ≤ j → G i ↪[L] G j} [DirectedSystem G (fun i j h ↦ ⇑(f i j h))]
    (hmem : ∀ i, 𝔨.Mem (G i)) (hstr : ∀ i j (h : i ≤ j), 𝔨.IsStrongEmb (f i j h)) :
    𝔨.Mem (Language.DirectLimit G f) ∧
      ∀ i, 𝔨.IsStrongEmb (Language.DirectLimit.of L ι G f i) := by
  let M := Language.DirectLimit G f
  let S : ι → L.Substructure M := fun i ↦ (Language.DirectLimit.of L ι G f i).toHom.range
  have hmono : Monotone S := fun i j hij x ⟨y, hy⟩ ↦ ⟨f i j hij y, hy ▸ Language.DirectLimit.of_f⟩
  have hmemS (i : ι) : 𝔨.Mem (S i) :=
    𝔨.mem_of_equiv (hmem i) (Language.DirectLimit.of L ι G f i).equivRange
  have hstrS : ∀ ⦃i j⦄ (hle : i ≤ j), 𝔨.IsStrongEmb (Substructure.inclusion (hmono hle)) :=
    fun i j hij ↦ by
      let ei := (Language.DirectLimit.of L ι G f i).equivRange
      let ej := (Language.DirectLimit.of L ι G f j).equivRange
      have hcomm : ej.toEmbedding.comp (f i j hij) =
          (Substructure.inclusion (hmono hij)).comp ei.toEmbedding := by
        ext x; exact Language.DirectLimit.of_f (L := L) (f := f) (hij := hij)
      have hfac : Substructure.inclusion (hmono hij) =
          ej.toEmbedding.comp ((f i j hij).comp ei.symm.toEmbedding) := by
        ext x; simpa [Embedding.comp_apply] using
          congrArg (fun y : S j ↦ y.1) (DFunLike.congr_fun hcomm (ei.symm x)).symm
      rw [hfac]
      exact 𝔨.isStrongEmb_comp (hmemS i) (hmem j) (hmemS j)
        (𝔨.isStrongEmb_comp (hmemS i) (hmem i) (hmem j)
          (𝔨.isStrongEmb_equiv (hmemS i) ei.symm) (hstr i j hij))
        (𝔨.isStrongEmb_equiv (hmem j) ej)
  obtain ⟨hsupMem, hsupStr⟩ := hAEC.hasChainUnion.1 hmono hmemS hstrS
  have htop : (⨆ i, S i) = ⊤ := Language.DirectLimit.iSup_range_of_eq_top
  let eTop : ↥(⨆ i, S i) ≃[L] M := Substructure.topEquiv.comp (substructureEqEquiv htop)
  have hM : 𝔨.Mem M := 𝔨.mem_of_equiv hsupMem eTop
  refine ⟨hM, fun i ↦ ?_⟩
  let ei := (Language.DirectLimit.of L ι G f i).equivRange
  have hfac : Language.DirectLimit.of L ι G f i =
      eTop.toEmbedding.comp ((Substructure.inclusion (le_iSup S i)).comp ei.toEmbedding) := by
    ext x; rfl
  rw [hfac]
  exact 𝔨.isStrongEmb_comp (hmem i) hsupMem hM
    (𝔨.isStrongEmb_comp (hmem i) (hmemS i) hsupMem
      (𝔨.isStrongEmb_equiv (hmem i) ei) (hsupStr i))
    (𝔨.isStrongEmb_equiv hsupMem eTop)

/-- Any compatible cocone of strong embeddings out of a linearly ordered directed system induces
a strong embedding `Language.DirectLimit.lift` into an AEC model `P`. -/
theorem IsAEC.isStrongEmb_directLimit_lift {𝔨 : StructureClass.{u, v, w} L} {ls : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) {ι : Type w} [LinearOrder ι] [Nonempty ι]
    {G : ι → Type w} [∀ i, L.Structure (G i)]
    {f : ∀ i j, i ≤ j → G i ↪[L] G j} [DirectedSystem G (fun i j h ↦ ⇑(f i j h))]
    (hmem : ∀ i, 𝔨.Mem (G i)) (hstr : ∀ i j (h : i ≤ j), 𝔨.IsStrongEmb (f i j h))
    {P : Type w} [L.Structure P] (hP : 𝔨.Mem P)
    (g : ∀ i, G i ↪[L] P) (hg : ∀ i j hij x, g j (f i j hij x) = g i x)
    (hgStr : ∀ i, 𝔨.IsStrongEmb (g i)) :
    𝔨.IsStrongEmb (Language.DirectLimit.lift L ι G f g hg) := by
  have hM := (IsAEC.hasDirectLimit hAEC hmem hstr).1
  let liftE := Language.DirectLimit.lift L ι G f g hg
  let S : ι → L.Substructure P := fun i ↦ (g i).toHom.range
  have hmono : Monotone S := fun i j hij x ⟨y, hy⟩ ↦ ⟨f i j hij y, (hg i j hij y).trans hy⟩
  have hstrong (i : ι) : 𝔨.StrongSub (S i) :=
    (𝔨.isStrongEmb_iff_strongSub_range (hmem i) hP (g i)).mp (hgStr i)
  have hsupStrong : 𝔨.StrongSub (⨆ i, S i) := hAEC.hasChainUnion.2 hmono hP hstrong
  have hrng : liftE.toHom.range = ⨆ i, S i := le_antisymm
    (fun _ ⟨z, hz⟩ ↦ by
      obtain ⟨i, x, rfl⟩ := Language.DirectLimit.exists_of z
      exact le_iSup S i ⟨x, by simpa [liftE] using hz⟩)
    (iSup_le fun i _ ⟨x, hx⟩ ↦ ⟨Language.DirectLimit.of L ι G f i x, by
      simpa [liftE] using hx⟩)
  have hrngMem : 𝔨.Mem liftE.toHom.range :=
    𝔨.mem_of_equiv hsupStrong.1 (substructureEqEquiv hrng.symm)
  exact (𝔨.isStrongEmb_iff_strongSub_range hM hP liftE).mpr
    (strongSub_iSup_of_eq 𝔨 hrng hrngMem hsupStrong hP)

/-- Non-vacuity witness: `StructureClass.ofTheoryElem` over `Language.empty` has
`HasDirectedUnion`. -/
theorem hasDirectedUnion_ofTheoryElem_empty (T : Language.empty.Theory) :
    HasDirectedUnion (StructureClass.ofTheoryElem.{0, 0, w} T) :=
  IsAEC.hasDirectedUnion
    (StructureClass.isAEC_ofTheoryElem_of_card_le T (ls := (ℵ₀ : Cardinal.{w})) le_rfl (by simp))

end DirectedUnions

/-! ### 2. Shelah's Presentation Theorem -/

section ShelahPresentation

variable {L : Language.{u, v}}

/-- An $\mathcal{L}$-structure $M$ omits a first-order $n$-type $p$. -/
def OmitsFirstOrderType (M : Type w) [L.Structure M] {n : ℕ}
    (p : Set (L.BoundedFormula Empty n)) : Prop :=
  ∀ a : Fin n → M, ∃ φ ∈ p, ¬ φ.Realize Empty.elim a

/-- Definitional unfolding of `OmitsFirstOrderType`. -/
theorem omitsFirstOrderType_def (M : Type w) [L.Structure M] {n : ℕ}
    (p : Set (L.BoundedFormula Empty n)) :
    OmitsFirstOrderType M p = (∀ a : Fin n → M, ∃ φ ∈ p, ¬ φ.Realize Empty.elim a) := by rfl

/-- Equivalence characterization of `OmitsFirstOrderType`. -/
@[simp, grind =] theorem omitsFirstOrderType_iff (M : Type w) [L.Structure M] {n : ℕ}
    (p : Set (L.BoundedFormula Empty n)) :
    OmitsFirstOrderType M p ↔ ∀ a : Fin n → M, ∃ φ ∈ p, ¬ φ.Realize Empty.elim a := by rfl

/-- An $\mathcal{L}$-structure $M$ omits every type in a family $\Gamma$. -/
def OmitsTypeFamily (M : Type w) [L.Structure M]
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) : Prop :=
  ∀ p ∈ Γ, OmitsFirstOrderType M p.2

/-- Definitional unfolding of `OmitsTypeFamily`. -/
theorem omitsTypeFamily_def (M : Type w) [L.Structure M]
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) :
    OmitsTypeFamily M Γ = (∀ p ∈ Γ, OmitsFirstOrderType M p.2) := by rfl

/-- Equivalence characterization of `OmitsTypeFamily`. -/
@[simp, grind =] theorem omitsTypeFamily_iff (M : Type w) [L.Structure M]
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) :
    OmitsTypeFamily M Γ ↔ ∀ p ∈ Γ, OmitsFirstOrderType M p.2 := by rfl

/-- An $\mathcal{L}$-structure $M$ omits a quantifier-free type family $\Gamma$. -/
def OmitsQFTypeFamily (M : Type w) [L.Structure M]
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) : Prop :=
  (∀ p ∈ Γ, ∀ φ ∈ p.2, φ.IsQF) ∧ OmitsTypeFamily M Γ

/-- Definitional unfolding of `OmitsQFTypeFamily`. -/
theorem omitsQFTypeFamily_def (M : Type w) [L.Structure M]
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) :
    OmitsQFTypeFamily M Γ = ((∀ p ∈ Γ, ∀ φ ∈ p.2, φ.IsQF) ∧ OmitsTypeFamily M Γ) := by rfl

/-- Equivalence characterization of `OmitsQFTypeFamily`. -/
@[simp, grind =] theorem omitsQFTypeFamily_iff (M : Type w) [L.Structure M]
    (Γ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) :
    OmitsQFTypeFamily M Γ ↔ (∀ p ∈ Γ, ∀ φ ∈ p.2, φ.IsQF) ∧ OmitsTypeFamily M Γ := by rfl

/-- Any structure omits the empty type family. -/
theorem omitsQFTypeFamily_empty (M : Type w) [L.Structure M] :
    OmitsQFTypeFamily M (∅ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))) :=
  ⟨fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- Monotonicity of type-family omission under subset inclusion. -/
theorem OmitsTypeFamily.mono {M : Type w} [L.Structure M]
    {Γ₁ Γ₂ : Set (Σ n : ℕ, Set (L.BoundedFormula Empty n))}
    (hsub : Γ₁ ⊆ Γ₂) (h : OmitsTypeFamily M Γ₂) : OmitsTypeFamily M Γ₁ :=
  fun p hp ↦ h p (hsub hp)

/-- Positive and negative witness for quantifier-free type omission: `PUnit` omits the
quantifier-free distinct-pair 2-type `{∼(x₀ = x₁)}` while `Bool` realizes it. -/
theorem omitsQFTypeFamily_distinctPair_witness :
    let _ : Language.empty.Structure PUnit := ⟨fun f ↦ f.elim, fun r ↦ r.elim⟩
    let _ : Language.empty.Structure Bool := ⟨fun f ↦ f.elim, fun r ↦ r.elim⟩
    let φ : Language.empty.BoundedFormula Empty 2 :=
      ∼((Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inr 1)))
    let Γ : Set (Σ n : ℕ, Set (Language.empty.BoundedFormula Empty n)) := {⟨2, {φ}⟩}
    OmitsQFTypeFamily PUnit Γ ∧ ¬ OmitsQFTypeFamily Bool Γ := by
  intro _ _ φ Γ
  refine ⟨⟨fun p hp ψ hψ ↦ ?_, fun p hp a ↦ ?_⟩, fun ⟨_, hO⟩ ↦ ?_⟩
  · obtain rfl := Set.mem_singleton_iff.mp hp
    obtain rfl := Set.mem_singleton_iff.mp hψ
    exact (BoundedFormula.IsAtomic.equal _ _).isQF.not
  · obtain rfl := Set.mem_singleton_iff.mp hp
    refine ⟨φ, Set.mem_singleton_iff.mpr rfl, ?_⟩
    simp [φ, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual]
  · obtain ⟨ψ, hψ, hnr⟩ := hO ⟨2, {φ}⟩ rfl ![false, true]
    obtain rfl := Set.mem_singleton_iff.mp hψ
    exact hnr (by simp [φ, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual])

private abbrev presLang (L : Language.{u, v}) (ls : Cardinal.{w}) : Language.{max u w, v} :=
  ⟨fun n ↦ ULift.{w} (L.Functions n) ⊕ ULift.{u} ls.out, L.Relations⟩

private abbrev presFun (L : Language.{u, v}) (ls : Cardinal.{w}) (n : ℕ) (α : ls.out) :
    (presLang L ls).Functions n := Sum.inr ⟨α⟩

private def presLHom (L : Language.{u, v}) (ls : Cardinal.{w}) : L →ᴸ presLang L ls :=
  ⟨fun {_} f ↦ Sum.inl ⟨f⟩, fun {_} r ↦ r⟩

private lemma card_presLang_le (L : Language.{u, v}) {ls : Cardinal.{w}} (hls : ℵ₀ ≤ ls)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls) :
    (presLang L ls).card ≤ Cardinal.lift.{max u v} ls := by
  rw [Language.card_eq_card_functions_add_card_relations]
  simp only [Cardinal.mk_sum, Cardinal.mk_uLift, Cardinal.lift_add, Cardinal.lift_lift,
    Cardinal.mk_out, Cardinal.sum_add_distrib', Cardinal.sum_const, Cardinal.mk_nat,
    Cardinal.lift_aleph0, Cardinal.lift_id, Cardinal.lift_uzero]
  have h1 : (Cardinal.sum fun l ↦ Cardinal.lift.{max v w} #(L.Functions l)) +
      Cardinal.sum (fun l ↦ Cardinal.lift.{max u w} #(L.Relations l)) ≤
        Cardinal.lift.{max u v} ls := by
    simpa only [Language.card_eq_card_functions_add_card_relations, Cardinal.lift_add,
      Cardinal.lift_sum, Cardinal.lift_lift] using hL
  rw [add_assoc, add_comm (ℵ₀ * Cardinal.lift.{max u v} ls), ← add_assoc, Cardinal.mul_eq_right
    (Cardinal.aleph0_le_lift.mpr hls) (Cardinal.aleph0_le_lift.mpr hls) (by simp)]
  exact (add_le_add h1 le_rfl).trans (by rw [← Cardinal.lift_add, Cardinal.add_eq_self hls])

private noncomputable abbrev finImg {M : Type w} {n : ℕ} (x : Fin n → M) : Finset M :=
  @Finset.image _ _ (Classical.decEq M) x Finset.univ

private def PresCanonical (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w})
    (M : Type w) [L.Structure M] (S₁ : (presLang L ls).Structure M) : Prop :=
  𝔨.Mem M ∧ (presLHom L ls).IsExpansionOn M ∧
    ∃ N : Finset M → L.Substructure M, (∀ s : Finset M, (s : Set M) ⊆ N s ∧ 𝔨.StrongSub (N s)) ∧
      (∀ s t : Finset M, s ⊆ t → N s ≤ N t) ∧ ∀ (n : ℕ) (x : Fin n → M),
        Set.range (fun α : ls.out ↦ S₁.funMap (presFun L ls n α) x) = (N (finImg x) : Set M)

private lemma exists_presCanonical (𝔨 : StructureClass.{u, v, w} L) {ls : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls)
    (hNe : ∀ (M : Type w) [L.Structure M], 𝔨.Mem M → Nonempty M)
    {M : Type w} [L.Structure M] (hM : 𝔨.Mem M) :
    ∃ S₁ : (presLang L ls).Structure M, PresCanonical 𝔨 ls M S₁ := by
  classical
  let R (s : Finset M) := {S : L.Substructure M // (s : Set M) ⊆ S ∧ 𝔨.StrongSub S ∧ #S ≤ ls}
  let step : ∀ s : Finset M, (∀ t, t.card < s.card → R t) → R s := fun s rec ↦ by
    let A : Set M := (s : Set M) ∪ ⋃ t : {t : Finset M // t ⊂ s},
      ((rec t.1 (Finset.card_lt_card t.2)).1 : Set M)
    have hss : Finite {t : Finset M // t ⊂ s} := Finite.of_injective
      (fun t ↦ (⟨t.1, Finset.mem_powerset.mpr t.2.subset⟩ : s.powerset))
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : s.powerset ↦ x.1) h)
    have hA : #A ≤ ls := (Cardinal.mk_union_le _ _).trans ((add_le_add
      (by simpa using (Cardinal.natCast_le_aleph0 (n := s.card)).trans hls)
      (Cardinal.mk_iUnion_le_sum_mk.trans ((Cardinal.sum_le_sum _ _ fun
        t : {t : Finset M // t ⊂ s} ↦ (rec t.1 (Finset.card_lt_card t.2)).2.2.2).trans
        (by simpa using (mul_le_mul' ((Cardinal.lt_aleph0_iff_finite.mpr hss).le.trans hls)
          le_rfl).trans (Cardinal.mul_eq_self hls).le)))).trans (Cardinal.add_eq_self hls).le)
    let wit := hAEC.hasLSNumber M hM A
    exact ⟨wit.choose, Set.subset_union_left.trans wit.choose_spec.1,
      wit.choose_spec.2.1, wit.choose_spec.2.2.trans (max_le hA le_rfl)⟩
  let build := (InvImage.wf (Finset.card : Finset M → ℕ) Nat.lt_wfRel.wf).fix step
  have henum (s : Finset M) : ∃ f : ls.out → (build s).1, Function.Surjective f := by
    have : Nonempty (build s).1 := hNe _ (build s).2.2.1.1
    have hle : #((build s).1) ≤ #ls.out := by rw [Cardinal.mk_out]; exact (build s).2.2.2
    obtain ⟨f⟩ := (Cardinal.le_def _ _).mp hle; exact ⟨Function.invFun f,
      Function.invFun_surjective f.injective⟩
  let S₁ : (presLang L ls).Structure M :=
    { funMap := fun {n} fn x ↦ match fn with
        | Sum.inl ⟨f⟩ => @Structure.funMap L M _ n f x
        | Sum.inr ⟨α⟩ => ((henum (finImg x)).choose α : M)
      RelMap := fun {n} r x ↦ @Structure.RelMap L M _ n r x }
  refine ⟨S₁, hM, ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, fun s ↦ (build s).1,
    fun s ↦ ⟨(build s).2.1, (build s).2.2.1⟩, fun s t hst ↦ ?_, fun n x ↦ Set.ext fun y ↦ ?_⟩
  · rcases ssubset_or_eq_of_subset hst with hss | rfl
    · intro x hx; change x ∈ (build t).1; dsimp only [build]; rw [WellFounded.fix_eq]
      exact (hAEC.hasLSNumber M hM _).choose_spec.1 (Or.inr (Set.mem_iUnion.mpr ⟨⟨s, hss⟩, hx⟩))
    · exact le_rfl
  · exact ⟨fun ⟨α, hα⟩ ↦ hα ▸ ((henum (finImg x)).choose α).2, fun hy ↦
      let ⟨α, hα⟩ := (henum (finImg x)).choose_spec ⟨y, hy⟩; ⟨α, congrArg Subtype.val hα⟩⟩

private noncomputable def presBadTypes (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w}) :
    Set (Σ n : ℕ, Set ((presLang L ls).BoundedFormula Empty n)) :=
  { q | (∀ φ ∈ q.2, φ.IsQF) ∧
    (∀ φ : (presLang L ls).BoundedFormula Empty q.1, φ.IsQF → φ ∈ q.2 ∨ φ.not ∈ q.2) ∧
    ¬ ∃ (M₀ : Type w) (_ : L.Structure M₀) (S₀ : (presLang L ls).Structure M₀)
        (_ : PresCanonical 𝔨 ls M₀ S₀) (c : Fin q.1 → M₀),
        ∀ φ ∈ q.2, @BoundedFormula.Realize (presLang L ls) M₀ S₀ Empty q.1 φ Empty.elim c }

private lemma exists_canonical_of_omits (𝔨 : StructureClass.{u, v, w} L) (ls : Cardinal.{w})
    {M : Type w} (S : (presLang L ls).Structure M)
    (hOmit : @OmitsTypeFamily (presLang L ls) M S (presBadTypes 𝔨 ls)) {n : ℕ} (a : Fin n → M) :
    ∃ (M₀ : Type w) (_ : L.Structure M₀) (S₀ : (presLang L ls).Structure M₀),
      PresCanonical 𝔨 ls M₀ S₀ ∧ ∃ c : Fin n → M₀,
        ∀ φ : (presLang L ls).BoundedFormula Empty n, φ.IsQF →
          (@BoundedFormula.Realize (presLang L ls) M S Empty n φ Empty.elim a ↔
            @BoundedFormula.Realize (presLang L ls) M₀ S₀ Empty n φ Empty.elim c) := by
  let q := { φ : (presLang L ls).BoundedFormula Empty n |
    φ.IsQF ∧ @BoundedFormula.Realize (presLang L ls) M S Empty n φ Empty.elim a }
  have hq : (⟨n, q⟩ : Σ k, Set ((presLang L ls).BoundedFormula Empty k)) ∉ presBadTypes 𝔨 ls :=
    fun h ↦ let ⟨_, hq, hn⟩ := hOmit ⟨n, q⟩ h a; hn hq.2
  simp only [presBadTypes, Set.mem_ofPred_eq, not_and, Classical.not_not] at hq
  obtain ⟨M₀, inst₀, S₀, hcan, c, hc⟩ := hq (fun _ h ↦ h.1) fun φ hφ ↦ by
    by_cases hr : @BoundedFormula.Realize (presLang L ls) M S Empty n φ Empty.elim a
    exacts [Or.inl ⟨hφ, hr⟩, Or.inr ⟨hφ.not, hr⟩]
  exact ⟨M₀, inst₀, S₀, hcan, c, fun φ hφ ↦ ⟨fun ha ↦ hc φ ⟨hφ, ha⟩,
    fun hcr ↦ by_contra fun ha ↦ hc φ.not ⟨hφ.not, ha⟩ hcr⟩⟩

private noncomputable def finsetEnum {M : Type w} (s : Finset M) : Fin s.card → M :=
  fun i ↦ ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm i).1

private lemma range_finsetEnum {M : Type w} (s : Finset M) : Set.range (finsetEnum s) =
    (s : Set M) :=
  Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm i).2,
    fun hx ↦ ⟨Fintype.equivFinOfCardEq (Fintype.card_coe s) ⟨x, hx⟩, by simp [finsetEnum]⟩⟩

private lemma pres_eq_transfer {L' : Language.{u, v}} {M M₀ : Type w}
    (S : L'.Structure M) (S₀ : L'.Structure M₀) {n : ℕ} {a : Fin n → M} {c : Fin n → M₀}
    (htp : ∀ φ : L'.BoundedFormula Empty n, φ.IsQF →
      (@BoundedFormula.Realize L' M S Empty n φ Empty.elim a ↔
        @BoundedFormula.Realize L' M₀ S₀ Empty n φ Empty.elim c))
    (t₁ t₂ : L'.Term (Empty ⊕ Fin n)) :
    @Term.realize L' M S _ (Sum.elim Empty.elim a) t₁ =
        @Term.realize L' M S _ (Sum.elim Empty.elim a) t₂ ↔
      @Term.realize L' M₀ S₀ _ (Sum.elim Empty.elim c) t₁ =
        @Term.realize L' M₀ S₀ _ (Sum.elim Empty.elim c) t₂ := by
  simpa [BoundedFormula.realize_bdEqual] using
    htp (t₁.bdEqual t₂) (BoundedFormula.IsAtomic.equal t₁ t₂).isQF

private lemma pres_funMap_eq_iff {ls : Cardinal.{w}} {M M₀ : Type w}
    (S : (presLang L ls).Structure M) (S₀ : (presLang L ls).Structure M₀)
    {m k r : ℕ} {a : Fin m → M} {c : Fin m → M₀}
    (htp : ∀ φ : (presLang L ls).BoundedFormula Empty m, φ.IsQF →
      (@BoundedFormula.Realize (presLang L ls) M S Empty m φ Empty.elim a ↔
        @BoundedFormula.Realize (presLang L ls) M₀ S₀ Empty m φ Empty.elim c))
    (ι₁ : Fin k → Fin m) (ι₂ : Fin r → Fin m) (α β : ls.out) :
    S.funMap (presFun L ls k α) (a ∘ ι₁) = S.funMap (presFun L ls r β) (a ∘ ι₂) ↔
      S₀.funMap (presFun L ls k α) (c ∘ ι₁) = S₀.funMap (presFun L ls r β) (c ∘ ι₂) := by
  simpa [Term.realize_func, Function.comp_def] using pres_eq_transfer S S₀ htp
    (Term.func (presFun L ls k α) fun i ↦ Term.var (Sum.inr (ι₁ i)))
    (Term.func (presFun L ls r β) fun j ↦ Term.var (Sum.inr (ι₂ j)))

private lemma exists_presPickEquiv {ls : Cardinal.{w}} {M M₀ : Type w}
    [L.Structure M] [inst₀ : L.Structure M₀] (S : (presLang L ls).Structure M)
    (S₀ : (presLang L ls).Structure M₀) (hexp : (presLHom L ls).IsExpansionOn M)
    (hexp₀ : (presLHom L ls).IsExpansionOn M₀) {m r : ℕ} {a : Fin m → M} {c : Fin m → M₀}
    (htp : ∀ φ : (presLang L ls).BoundedFormula Empty m, φ.IsQF →
      (@BoundedFormula.Realize (presLang L ls) M S Empty m φ Empty.elim a ↔
        @BoundedFormula.Realize (presLang L ls) M₀ S₀ Empty m φ Empty.elim c))
    (idx : Fin r → Fin m) (B_u : L.Substructure M) (N_u : L.Substructure M₀)
    (hB_u : (B_u : Set M) = Set.range (fun α : ls.out ↦ S.funMap (presFun L ls r α) (a ∘ idx)))
    (hN_u : (N_u : Set M₀) = Set.range (fun α : ls.out ↦ S₀.funMap (presFun L ls r α) (c ∘ idx))) :
    ∃ e : ↥B_u ≃[L] ↥N_u, ∀ (x : ↥B_u) {α : ls.out},
      S.funMap (presFun L ls r α) (a ∘ idx) = x.1 →
      (e x).1 = S₀.funMap (presFun L ls r α) (c ∘ idx) := by
  let pα (x : ↥B_u) := (Set.mem_range.mp (hB_u ▸ SetLike.mem_coe.mpr x.2)).choose
  have hpα (x : ↥B_u) : S.funMap (presFun L ls r (pα x)) (a ∘ idx) = x.1 :=
    (Set.mem_range.mp (hB_u ▸ SetLike.mem_coe.mpr x.2)).choose_spec
  let pβ (y : ↥N_u) := (Set.mem_range.mp (hN_u ▸ SetLike.mem_coe.mpr y.2)).choose
  have hpβ (y : ↥N_u) : S₀.funMap (presFun L ls r (pβ y)) (c ∘ idx) = y.1 :=
    (Set.mem_range.mp (hN_u ▸ SetLike.mem_coe.mpr y.2)).choose_spec
  let tm (α : ls.out) : (presLang L ls).Term (Empty ⊕ Fin m) :=
    Term.func (presFun L ls r α) fun j ↦ Term.var (Sum.inr (idx j))
  refine ⟨{
    toFun := fun x ↦ ⟨S₀.funMap (presFun L ls r (pα x)) (c ∘ idx),
      by rw [← SetLike.mem_coe, hN_u]; exact ⟨pα x, rfl⟩⟩
    invFun := fun y ↦ ⟨S.funMap (presFun L ls r (pβ y)) (a ∘ idx),
      by rw [← SetLike.mem_coe, hB_u]; exact ⟨pβ y, rfl⟩⟩
    left_inv := fun x ↦ Subtype.ext (((pres_funMap_eq_iff S S₀ htp idx idx _ _).mpr
      (hpβ _)).trans (hpα x))
    right_inv := fun y ↦ Subtype.ext (((pres_funMap_eq_iff S S₀ htp idx idx _ _).mp
      (hpα _)).trans (hpβ y))
    map_fun' := fun {n} fn x ↦ Subtype.ext <| by
      let α₀ := pα ⟨Structure.funMap fn fun i ↦ (x i).1, B_u.fun_mem fn _ fun i ↦ (x i).2⟩
      have hr := (pres_eq_transfer S S₀ htp (tm α₀)
        (Term.func ((presLHom L ls).onFunction fn) fun i ↦ tm (pα (x i)))).mp (by
          simpa [tm, Term.realize_func, hexp.map_onFunction, Function.comp_def, α₀] using
            (hpα _).trans (congrArg (Structure.funMap fn) (funext fun i ↦ (hpα (x i)).symm)))
      change S₀.funMap _ _ = @Structure.funMap L M₀ inst₀ n fn _
      simpa [tm, Term.realize_func, hexp₀.map_onFunction, Function.comp_def, α₀] using hr
    map_rel' := fun {n} R x ↦ by
      have hr := htp (((presLHom L ls).onRelation R).boundedFormula fun i ↦ tm (pα (x i)))
        (BoundedFormula.IsAtomic.rel _ _).isQF
      change @Structure.RelMap L M₀ inst₀ n R _ ↔ Structure.RelMap R fun i ↦ (x i).1
      rw [BoundedFormula.realize_rel, BoundedFormula.realize_rel, hexp.map_onRelation,
        hexp₀.map_onRelation] at hr
      rw [show (fun i ↦ (x i).1) = fun i ↦ S.funMap (presFun L ls r (pα (x i))) (a ∘ idx) from
        funext fun i ↦ (hpα (x i)).symm]
      simpa [tm, Term.realize_func, Function.comp_def] using hr.symm },
    fun x α hx ↦ (pres_funMap_eq_iff S S₀ htp idx idx _ α).mp ((hpα x).trans hx.symm)⟩

private lemma strongSub_of_pres_omits (𝔨 : StructureClass.{u, v, w} L) {ls : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) {M : Type w} [L.Structure M] (S : (presLang L ls).Structure M)
    (hexp : (presLHom L ls).IsExpansionOn M)
    (hOmit : @OmitsTypeFamily (presLang L ls) M S (presBadTypes 𝔨 ls)) :
    𝔨.Mem M ∧ ∃ B : Finset M → L.Substructure M, Monotone B ∧ ∀ s : Finset M, (s : Set M) ⊆ B s ∧
      (B s : Set M) = Set.range (fun α : ls.out ↦ S.funMap (presFun L ls _ α) (finsetEnum s)) ∧
      𝔨.StrongSub (B s) := by
  classical
  let _ : (presLang L ls).Structure M := S
  have hB_aux (s : Finset M) : ∃ B : L.Substructure M,
      (B : Set M) = Set.range (fun α : ls.out ↦ S.funMap (presFun L ls _ α) (finsetEnum s)) ∧
      (s : Set M) ⊆ B := by
    obtain ⟨M₀, inst₀, S₀, ⟨_, hexp₀, N₀, hN₀_p, _, hN₀_r⟩, c, htp⟩ :=
      exists_canonical_of_omits 𝔨 ls S hOmit (finsetEnum s)
    let _ := inst₀; let _ := S₀; let tm (α : ls.out) : (presLang L ls).Term (Empty ⊕ Fin s.card) :=
      Term.func (presFun L ls _ α) fun j ↦ Term.var (Sum.inr j)
    refine ⟨{ carrier := Set.range (fun α : ls.out ↦ S.funMap (presFun L ls _ α) (finsetEnum s))
              fun_mem := fun {n} f x hx ↦ by
                choose αs hαs using hx
                have hf : @Structure.funMap L M₀ inst₀ n f
                    (fun i ↦ S₀.funMap (presFun L ls _ (αs i)) c) ∈ (N₀ (finImg c) : Set M₀) :=
                  (N₀ (finImg c)).fun_mem f _ fun i ↦ by
                    change S₀.funMap _ _ ∈ (N₀ (finImg c) : Set M₀)
                    rw [← hN₀_r _ c]; exact ⟨αs i, rfl⟩
                rw [← hN₀_r _ c] at hf; obtain ⟨β, hβ⟩ := hf
                refine ⟨β, ?_⟩; rw [show x = _ from funext fun i ↦ (hαs i).symm]
                simpa [tm, Term.realize_func, hexp.map_onFunction] using
                  ((pres_eq_transfer S S₀ htp (Term.func ((presLHom L ls).onFunction f) fun i ↦
                    tm (αs i)) (tm β)).mpr (by
                      simpa [tm, Term.realize_func, hexp₀.map_onFunction] using hβ.symm)).symm },
      rfl, fun x hx ↦ by
        obtain ⟨i, rfl⟩ := (range_finsetEnum s).symm ▸ hx
        have hci : c i ∈ (N₀ (finImg c) : Set M₀) :=
          (hN₀_p _).1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_univ i)))
        rw [← hN₀_r _ c] at hci; obtain ⟨α, hα⟩ := hci
        exact ⟨α, by simpa [tm, Term.realize_func] using
          (pres_eq_transfer S S₀ htp (tm α) (Term.var (Sum.inr i))).mpr (by simpa [tm] using hα)⟩⟩
  let B (s : Finset M) := (hB_aux s).choose
  have hB_ran (s) := (hB_aux s).choose_spec.1; have hB_sub (s) := (hB_aux s).choose_spec.2
  have hpair (s t : Finset M) (hst : s ⊆ t) : B s ≤ B t ∧ 𝔨.Mem (B s) ∧ 𝔨.Mem (B t) ∧
      ∀ hle : B s ≤ B t, 𝔨.IsStrongEmb (Substructure.inclusion hle) := by
    let k := s.card; let m := t.card; let a : Fin (k + m) → M :=
      Fin.append (finsetEnum s) (finsetEnum t)
    obtain ⟨M₀, inst₀, S₀, ⟨hM₀_mem, hexp₀, N₀, hN₀_p, hN₀_m, hN₀_r⟩, c, htp⟩ :=
      exists_canonical_of_omits 𝔨 ls S hOmit a
    let _ := inst₀; let _ := S₀; let c_s : Fin k → M₀ := c ∘ Fin.castAdd m
    let c_t : Fin m → M₀ := c ∘ Fin.natAdd k
    have hsub_img : finImg c_s ⊆ finImg c_t := fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have ht : finsetEnum s i ∈ (t : Set M) :=
        hst (Finset.mem_coe.mp ((range_finsetEnum s).symm ▸ ⟨i, rfl⟩))
      rw [← range_finsetEnum t] at ht; obtain ⟨j, hj⟩ := ht
      have h0 := (pres_eq_transfer S S₀ htp (Term.var (Sum.inr (Fin.castAdd m i)))
        (Term.var (Sum.inr (Fin.natAdd k j)))).mp (by simpa [a, Fin.append_left,
          Fin.append_right] using hj.symm)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simpa [c_s, c_t] using h0.symm⟩
    let Ns₀ := N₀ (finImg c_s); let Nt₀ := N₀ (finImg c_t); have hNs_le_Nt := hN₀_m _ _ hsub_img
    have hB_le : B s ≤ B t := fun x hx ↦ by
      change x ∈ (B s : Set M) at hx; rw [hB_ran s] at hx; obtain ⟨α, rfl⟩ := hx
      have hx₀ : S₀.funMap (presFun L ls k α) c_s ∈ (Nt₀ : Set M₀) :=
        hNs_le_Nt (by rw [← SetLike.mem_coe, ← hN₀_r _ c_s]; exact ⟨α, rfl⟩)
      rw [← hN₀_r _ c_t] at hx₀; obtain ⟨β, hβ⟩ := hx₀; change _ ∈ (B t : Set M); rw [hB_ran t]
      exact ⟨β, by simpa [a, Function.comp_def, Fin.append_left, Fin.append_right] using
        ((pres_funMap_eq_iff S S₀ htp (Fin.castAdd m) (Fin.natAdd k) α β).mpr hβ.symm).symm⟩
    have hBs_ran : (B s : Set M) = Set.range (fun α : ls.out ↦
        S.funMap (presFun L ls k α) (a ∘ Fin.castAdd m)) := by
      rw [hB_ran s]; congr; ext α; congr; ext i; simp [a]
    have hBt_ran : (B t : Set M) = Set.range (fun α : ls.out ↦
        S.funMap (presFun L ls m α) (a ∘ Fin.natAdd k)) := by
      rw [hB_ran t]; congr; ext α; congr; ext j; simp [a]
    obtain ⟨e_s, he_s⟩ := exists_presPickEquiv S S₀ hexp hexp₀ htp
      (Fin.castAdd m) (B s) Ns₀ hBs_ran (hN₀_r k c_s).symm
    obtain ⟨e_t, he_t⟩ := exists_presPickEquiv S S₀ hexp hexp₀ htp
      (Fin.natAdd k) (B t) Nt₀ hBt_ran (hN₀_r m c_t).symm
    have hm_s := 𝔨.mem_of_equiv (hN₀_p _).2.1 e_s.symm
    have hm_t := 𝔨.mem_of_equiv (hN₀_p _).2.1 e_t.symm
    refine ⟨hB_le, hm_s, hm_t, fun hle ↦ ?_⟩
    have hcomm : e_t.toEmbedding.comp (Substructure.inclusion hle) =
        (Substructure.inclusion hNs_le_Nt).comp e_s.toEmbedding := by
      ext x; obtain ⟨αs, h1⟩ := hBs_ran ▸ SetLike.mem_coe.mpr x.2
      obtain ⟨αt, h2⟩ := hBt_ran ▸ SetLike.mem_coe.mpr (Substructure.inclusion hle x).2
      change (e_t (Substructure.inclusion hle x)).1 = (e_s x).1; rw [he_t _ h2, he_s x h1]
      exact (pres_funMap_eq_iff S S₀ htp (Fin.natAdd k) (Fin.castAdd m) αt αs).mp (h2.trans h1.symm)
    have hfac : e_t.symm.toEmbedding.comp
        ((Substructure.inclusion hNs_le_Nt).comp e_s.toEmbedding) = Substructure.inclusion hle := by
      ext x; simpa [Embedding.comp_apply] using congrArg (fun y ↦ (e_t.symm y).1)
        (DFunLike.congr_fun hcomm x).symm
    exact hfac ▸ 𝔨.isStrongEmb_comp hm_s (hN₀_p _).2.1 hm_t
      (𝔨.isStrongEmb_comp hm_s (hN₀_p _).2.1 (hN₀_p _).2.1 (𝔨.isStrongEmb_equiv hm_s e_s)
        (hAEC.hasCoherence hM₀_mem hNs_le_Nt (hN₀_p _).2 (hN₀_p _).2))
      (𝔨.isStrongEmb_equiv (hN₀_p _).2.1 e_t.symm)
  have hB_mono : Monotone B := fun s t hst ↦ (hpair s t hst).1; have : Nonempty (Finset M) := ⟨∅⟩
  obtain ⟨hmem_sup, hstr_sup⟩ := (IsAEC.hasDirectedUnion hAEC).1 hB_mono
    (fun s ↦ (hpair s s le_rfl).2.1) fun s t hst ↦ (hpair s t hst).2.2.2 (hB_mono hst)
  have htop : (⨆ s : Finset M, B s) = ⊤ := eq_top_iff.mpr fun x _ ↦
    le_iSup B {x} (hB_sub {x} (Finset.mem_coe.mpr (Finset.mem_singleton_self x)))
  let eM : ↥(⨆ s : Finset M, B s) ≃[L] M := Substructure.topEquiv.comp (substructureEqEquiv htop)
  have hmem_M := 𝔨.mem_of_equiv hmem_sup eM
  exact ⟨hmem_M, B, hB_mono, fun s ↦ ⟨hB_sub s, hB_ran s, (hpair s s le_rfl).2.1,
    (show eM.toEmbedding.comp (Substructure.inclusion (le_iSup B s)) = (B s).subtype by ext; rfl) ▸
      𝔨.isStrongEmb_comp (hpair s s le_rfl).2.1 hmem_sup hmem_M (hstr_sup s)
        (𝔨.isStrongEmb_equiv hmem_sup eM)⟩⟩

/-- **Shelah's Presentation Theorem**: every AEC $\mathfrak{k}$ with Löwenheim–Skolem–Tarski
number $\mathrm{ls} \ge \max(\aleph_0, |\mathcal{L}|)$ (and nonempty members) is the reduct of the
class of models of a first-order theory $T_1$ of size $\le \mathrm{ls}$ omitting a family $\Gamma$
of at most $2^{\mathrm{ls}}$ quantifier-free types, and every $\mathcal{L}_1$-substructure of
such a model restricts to a $\mathfrak{k}$-strong substructure. -/
theorem aecPresentation_reductOmittingTypes (𝔨 : StructureClass.{u, v, w} L) {ls : Cardinal.{w}}
    (hAEC : 𝔨.IsAEC ls) (hls : ℵ₀ ≤ ls)
    (hL : Cardinal.lift.{w} L.card ≤ Cardinal.lift.{max u v} ls)
    (hNe : ∀ (M : Type w) [L.Structure M], 𝔨.Mem M → Nonempty M) :
    ∃ (L₁ : Language.{max u w, v}) (ϕ : L →ᴸ L₁) (T₁ : L₁.Theory)
      (Γ : Set (Σ n : ℕ, Set (L₁.BoundedFormula Empty n))),
      ϕ.Injective ∧ L₁.card ≤ Cardinal.lift.{max u v} ls ∧
      #T₁ ≤ Cardinal.lift.{max u v} ls ∧ #Γ ≤ Cardinal.lift.{max u v} (2 ^ ls) ∧
      (∀ p ∈ Γ, ∀ φ ∈ p.2, φ.IsQF) ∧
      (∀ (M : Type w) [L.Structure M],
        𝔨.Mem M ↔ ∃ (S₁ : L₁.Structure M), @LHom.IsExpansionOn L L₁ ϕ M _ S₁ ∧
          @Theory.Model L₁ M S₁ T₁ ∧ @OmitsQFTypeFamily L₁ M S₁ Γ) ∧
      (∀ (N : Type w) [L.Structure N] (S₂ : L₁.Structure N)
          (hexp : @LHom.IsExpansionOn L L₁ ϕ N _ S₂),
          @Theory.Model L₁ N S₂ T₁ → @OmitsQFTypeFamily L₁ N S₂ Γ →
          ∀ M : @L₁.Substructure N S₂,
            𝔨.StrongSub (@LHom.substructureReduct L N _ L₁ S₂ ϕ hexp M)) := by
  classical
  let L₁ := presLang L ls; let ϕ := presLHom L ls; let Γ := presBadTypes 𝔨 ls
  let T₁ : L₁.Theory := { σ : L₁.Sentence | ∀ (M : Type w) [L.Structure M]
    (S₁ : L₁.Structure M), PresCanonical 𝔨 ls M S₁ → @Sentence.Realize L₁ M S₁ σ }
  have hL₁_card : L₁.card ≤ Cardinal.lift.{max u v} ls := card_presLang_le L hls hL
  have hbf_card : #(Σ n : ℕ, L₁.BoundedFormula Empty n) ≤ Cardinal.lift.{max u v} ls :=
    BoundedFormula.card_le.trans (by
      simp only [Cardinal.mk_empty, Cardinal.lift_zero, zero_add, Cardinal.lift_uzero]
      exact max_le (Cardinal.aleph0_le_lift.mpr hls) hL₁_card)
  have hT₁_card : #T₁ ≤ Cardinal.lift.{max u v} ls := (Cardinal.mk_set_le T₁).trans
    ((Cardinal.mk_le_of_injective (f := fun σ : L₁.Sentence ↦ (⟨0, σ⟩ :
      Σ n, L₁.BoundedFormula Empty n)) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2).trans
        hbf_card)
  have hΓ_card : #Γ ≤ Cardinal.lift.{max u v} (2 ^ ls) := by
    let g : (Σ n : ℕ, Set (L₁.BoundedFormula Empty n)) →
        ULift.{max u v w} ℕ × Set (Σ n : ℕ, L₁.BoundedFormula Empty n) :=
      fun q ↦ (ULift.up q.1, Sigma.mk q.1 '' q.2)
    have hinj : Function.Injective g := fun ⟨n₁, p₁⟩ ⟨n₂, p₂⟩ h ↦ by
      obtain rfl := ULift.up.inj (Prod.ext_iff.mp h).1
      congr 1; exact Set.image_injective.mpr sigma_mk_injective (Prod.ext_iff.mp h).2
    have h2le : ℵ₀ ≤ (2 : Cardinal.{max u v w}) ^ Cardinal.lift.{max u v} ls :=
      (Cardinal.aleph0_le_lift.mpr hls).trans (Cardinal.cantor _).le
    calc #Γ ≤ #(Σ n : ℕ, Set (L₁.BoundedFormula Empty n)) := Cardinal.mk_set_le Γ
      _ ≤ #(ULift.{max u v w} ℕ × Set (Σ n : ℕ, L₁.BoundedFormula Empty n)) :=
          Cardinal.mk_le_of_injective hinj
      _ ≤ ℵ₀ * 2 ^ Cardinal.lift.{max u v} ls := by
          simpa using mul_le_mul' le_rfl (Cardinal.power_le_power_left two_ne_zero hbf_card)
      _ = Cardinal.lift.{max u v} (2 ^ ls) := by
          rw [Cardinal.mul_eq_right h2le h2le Cardinal.aleph0_ne_zero]; simp
  refine ⟨L₁, ϕ, T₁, Γ, ⟨fun {_} _ _ h ↦ ULift.up.inj (Sum.inl.inj h), fun {_} _ _ h ↦ h⟩,
    hL₁_card, hT₁_card, hΓ_card, fun _ hp ↦ hp.1, fun M _ ↦ ⟨fun hM ↦ ?_, fun ⟨S₁, hexp, _, _, hO⟩ ↦
      (strongSub_of_pres_omits 𝔨 hAEC S₁ hexp hO).1⟩, fun N _ S₂ hexp _ hOmit M ↦ ?_⟩
  · obtain ⟨S₁, hcan⟩ := exists_presCanonical 𝔨 hAEC hls hNe hM
    refine ⟨S₁, hcan.2.1, ⟨fun σ hσ ↦ hσ M S₁ hcan⟩, fun _ hp ↦ hp.1, fun q hq a ↦ ?_⟩
    by_contra hr; push Not at hr; exact hq.2.2 ⟨M, inferInstance, S₁, hcan, a, hr⟩
  · let _ : L₁.Structure N := S₂
    obtain ⟨hN_mem, B, hB_mono, hB_prop⟩ := strongSub_of_pres_omits 𝔨 hAEC S₂ hexp hOmit.2
    let S_map : Finset M → L.Substructure N := fun s ↦ B (s.map M.subtype.toEmbedding)
    have hS_sup : (⨆ s : Finset M, S_map s) = ϕ.substructureReduct M := le_antisymm
      (iSup_le fun s x hx ↦ by
        obtain ⟨α, rfl⟩ := (hB_prop _).2.1 ▸ SetLike.mem_coe.mpr hx
        exact M.fun_mem (presFun L ls _ α) _ fun i ↦ by
          rcases Finset.mem_map.mp (Finset.mem_coe.mp ((range_finsetEnum _).symm ▸
            Set.mem_range_self i)) with ⟨y, _, hy⟩
          exact hy ▸ y.2)
      fun x hx ↦ le_iSup S_map {⟨x, hx⟩} ((hB_prop _).1
        (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_singleton_self _, rfl⟩)))
    have : Nonempty (Finset M) := ⟨∅⟩
    have hstrong := (IsAEC.hasDirectedUnion hAEC).2 (S := S_map) (fun _ _ h ↦ hB_mono
      (Finset.map_subset_map.mpr h)) hN_mem fun s ↦ (hB_prop _).2.2
    exact strongSub_iSup_of_eq 𝔨 hS_sup.symm
      (𝔨.mem_of_equiv hstrong.1 (substructureEqEquiv hS_sup)) hstrong hN_mem

/-- Non-vacuity witness for Shelah's Presentation Theorem applied to `Language.empty`
infinite structures. -/
theorem aecPresentation_empty_witness :
    let 𝔨 := StructureClass.ofTheoryElem.{0, 0, 0} (Language.empty.infiniteTheory)
    ∃ (L₁ : Language.{0, 0}) (ϕ : Language.empty →ᴸ L₁) (T₁ : L₁.Theory)
      (Γ : Set (Σ n : ℕ, Set (L₁.BoundedFormula Empty n))),
      ϕ.Injective ∧ L₁.card ≤ (ℵ₀ : Cardinal.{0}) ∧
      #T₁ ≤ (ℵ₀ : Cardinal.{0}) ∧ #Γ ≤ (2 : Cardinal.{0}) ^ (ℵ₀ : Cardinal.{0}) ∧
      (∀ p ∈ Γ, ∀ φ ∈ p.2, φ.IsQF) ∧
      (∀ (M : Type 0) [Language.empty.Structure M],
        𝔨.Mem M ↔ ∃ (S₁ : L₁.Structure M), @LHom.IsExpansionOn Language.empty L₁ ϕ M _ S₁ ∧
          @Theory.Model L₁ M S₁ T₁ ∧ @OmitsQFTypeFamily L₁ M S₁ Γ) := by
  intro 𝔨
  have hAEC : 𝔨.IsAEC (ℵ₀ : Cardinal.{0}) :=
    StructureClass.isAEC_ofTheoryElem_of_card_le _ le_rfl (by simp)
  obtain ⟨L₁, ϕ, T₁, Γ, h1, h2, h3, h4, h5, h6, _⟩ :=
    aecPresentation_reductOmittingTypes 𝔨 hAEC le_rfl (by simp) fun _ _ h ↦ h.1
  exact ⟨L₁, ϕ, T₁, Γ, h1, by simpa using h2, by simpa using h3, by simpa using h4, h5, h6⟩

end ShelahPresentation

end ModelTheory.AECHanfRadoSelection
