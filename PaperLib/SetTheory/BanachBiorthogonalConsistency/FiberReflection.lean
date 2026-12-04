module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.Semibiorthogonal

import PaperLib.Topology.Connected.Lindenstrauss
import Mathlib.Algebra.FreeAlgebra.Cardinality
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Fiber Reflection and ZFC Semibiorthogonal Systems for Compacta of High Density

This module proves Todorcevic's unconditional ZFC theorem (formalized under standard Lean axioms)
that every compact Hausdorff space
`K : Type u` with `ℵ₁ < d(C(K, ℝ))` admits an `ω₁`-indexed semibiorthogonal system in
`C(K, ℝ) × StrongDual ℝ C(K, ℝ)`.

The proof splits into two complementary cases according to whether every family of open
subsets of `K` admits a countable subfamily with the same union (hereditary Lindelöfness):

1. **Non-hereditarily-Lindelöf case (`¬ OpenUnionCountable K`)**:
   Transfinite recursion along `ω₁` extracts a right-separated sequence `(t α)` paired with open
   sets `(U α)` such that `t α ∈ U α` and `t β ∉ U α` for all `α < β < ω₁`. Urysohn's lemma
   supplies `[0, 1]`-valued continuous functions `x α` with `x α (t α) = 1` and `x α = 0` on
   `(U α)ᶜ`; paired with Dirac evaluations `evalCLM ℝ (t α)`, `(x, f)` is semibiorthogonal.

2. **Hereditarily-Lindelöf case (`OpenUnionCountable K`)**:
   - **Length-`ω₂` separating family**: By Stone–Weierstrass and the rational `Algebra.adjoin ℚ`
     cardinality bound, no family of `≤ ℵ₁` continuous functions separates all points of `K`.
     Transfinite recursion along `ω₂` yields pairs `(a α, b α)` and `g α ∈ C(K, ℝ)` with
     `g α (a α) = 1`, `g α (b α) = 0`, and `g β (a α) = g β (b α)` for all `β < α`.
   - **Countable coordinate reflection**: For each `α < ω₂` and `q ∈ ℚ`, the fiber-range images
     `proj α '' {w | q ≤ g α w}` and `proj α '' {w | g α w ≤ q}` are closed in the product space;
     pulling back their open complements along `proj α` and applying `OpenUnionCountable K` gives
     a countable coordinate support `C α` below `α` controlling both fiber-range predicates.
   - **Elementary pressing-down on `ω₂`**: A self-contained `iSup` reflection argument produces
     `γ₀ < ω₂` such that `{α < ω₂ | γ₀ < α ∧ ∀ δ ∈ C α, δ < γ₀}` is unbounded in `ω₂`.
   - **Countable splitting fibers via compactness**: For each `x₀ ∈ K`, the set `badSet x₀` of
     unbounded-stage ordinals `α` where the fiber over `proj α x₀` straddles some rational gap
     `p < q` is countable; otherwise a strictly increasing `ω₁`-subsequence yields a finite
     intersection property inside the closed fiber over `γ₀`, whose compactness produces an
     uncountable open family with no countable subcover of its union.
   - **Uncountable biorthogonal extraction**: Choosing strictly increasing `(β ξ)` along `ω₁`
     above `⋃_{η < ξ} badSet (a (β η))` yields a continuous biorthogonal (hence semibiorthogonal)
     system `(g (β ξ), evalCLM ℝ (a (β ξ)) - evalCLM ℝ (b (β ξ)))` in `C(K, ℝ)`.

## Main declarations

- `TopologicalSpace.OpenUnionCountable`
- `ContinuousMap.exists_omega_one_isSemibiorthogonal_of_not_openUnionCountable`
- `ContinuousMap.exists_omega_one_isBiorthogonal_of_openUnionCountable_of_aleph_one_lt_density`
- `ContinuousMap.exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_density`
-/

@[expose] public section

open Cardinal Set TopologicalSpace

universe u

namespace TopologicalSpace

/-- A topological space `K` satisfies `OpenUnionCountable K` when every family of open subsets
admits a countable subfamily with the same union (an equivalent formulation of hereditary
Lindelöfness). -/
def OpenUnionCountable (K : Type u) [TopologicalSpace K] : Prop :=
  ∀ 𝒰 : Set (Set K), (∀ U ∈ 𝒰, IsOpen U) →
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ ⋃₀ 𝒱 = ⋃₀ 𝒰

theorem openUnionCountable_def (K : Type u) [TopologicalSpace K] :
    OpenUnionCountable K =
      (∀ 𝒰 : Set (Set K), (∀ U ∈ 𝒰, IsOpen U) →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ ⋃₀ 𝒱 = ⋃₀ 𝒰) := rfl

end TopologicalSpace

/-! ### Section 1: Ordinal Regularity and Elementary Pressing-Down on `ω₂` -/

section OrdinalHelpers

private abbrev OmegaOne : Type u := (Ordinal.omega 1 : Ordinal.{u}).ToType

private abbrev OmegaTwo : Type u := (Ordinal.omega 2 : Ordinal.{u}).ToType

private noncomputable def toOrd1 (ξ : OmegaOne.{u}) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := (Ordinal.omega 1 : Ordinal.{u}))).symm ξ).1

private lemma toOrd1_lt (ξ : OmegaOne.{u}) : toOrd1 ξ < Ordinal.omega 1 :=
  ((Ordinal.ToType.mk (o := (Ordinal.omega 1 : Ordinal.{u}))).symm ξ).2

private noncomputable def ofOrd1 (α : Ordinal.{u}) (h : α < Ordinal.omega 1) : OmegaOne.{u} :=
  Ordinal.ToType.mk ⟨α, h⟩

private lemma toOrd1_ofOrd1 {α : Ordinal.{u}} (h : α < Ordinal.omega 1) :
    toOrd1 (ofOrd1 α h) = α := by
  simp [toOrd1, ofOrd1]

private lemma toOrd1_lt_iff {ξ ζ : OmegaOne.{u}} : toOrd1 ξ < toOrd1 ζ ↔ ξ < ζ := by
  change ((Ordinal.ToType.mk.symm ξ).1 < (Ordinal.ToType.mk.symm ζ).1) ↔ ξ < ζ
  rw [← Subtype.mk_lt_mk]
  exact (Ordinal.ToType.mk (o := (Ordinal.omega 1 : Ordinal.{u}))).symm.lt_iff_lt

private lemma toOrd1_le_iff {ξ ζ : OmegaOne.{u}} : toOrd1 ξ ≤ toOrd1 ζ ↔ ξ ≤ ζ := by
  change ((Ordinal.ToType.mk.symm ξ).1 ≤ (Ordinal.ToType.mk.symm ζ).1) ↔ ξ ≤ ζ
  exact (Ordinal.ToType.mk (o := (Ordinal.omega 1 : Ordinal.{u}))).symm.le_iff_le

private noncomputable def toOrd2 (α : OmegaTwo.{u}) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := (Ordinal.omega 2 : Ordinal.{u}))).symm α).1

private lemma toOrd2_lt (α : OmegaTwo.{u}) : toOrd2 α < Ordinal.omega 2 :=
  ((Ordinal.ToType.mk (o := (Ordinal.omega 2 : Ordinal.{u}))).symm α).2

private noncomputable def ofOrd2 (α : Ordinal.{u}) (h : α < Ordinal.omega 2) : OmegaTwo.{u} :=
  Ordinal.ToType.mk ⟨α, h⟩

private lemma toOrd2_ofOrd2 {α : Ordinal.{u}} (h : α < Ordinal.omega 2) :
    toOrd2 (ofOrd2 α h) = α := by
  simp [toOrd2, ofOrd2]

private lemma toOrd2_lt_iff {α β : OmegaTwo.{u}} : toOrd2 α < toOrd2 β ↔ α < β := by
  change ((Ordinal.ToType.mk.symm α).1 < (Ordinal.ToType.mk.symm β).1) ↔ α < β
  rw [← Subtype.mk_lt_mk]
  exact (Ordinal.ToType.mk (o := (Ordinal.omega 2 : Ordinal.{u}))).symm.lt_iff_lt

private lemma toOrd2_le_iff {α β : OmegaTwo.{u}} : toOrd2 α ≤ toOrd2 β ↔ α ≤ β := by
  change ((Ordinal.ToType.mk.symm α).1 ≤ (Ordinal.ToType.mk.symm β).1) ↔ α ≤ β
  exact (Ordinal.ToType.mk (o := (Ordinal.omega 2 : Ordinal.{u}))).symm.le_iff_le

private lemma succ_aleph_one_eq_aleph_two :
    Order.succ (Cardinal.aleph 1 : Cardinal.{u}) = Cardinal.aleph 2 := by
  rw [Cardinal.succ_aleph]; norm_num

private lemma isRegular_aleph_two : (Cardinal.aleph 2 : Cardinal.{u}).IsRegular :=
  succ_aleph_one_eq_aleph_two ▸ Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 1)

private lemma mk_omegaOne : #(OmegaOne.{u}) = Cardinal.aleph 1 := by
  rw [Cardinal.mk_toType, Ordinal.card_omega]

private lemma not_countable_omegaOne : ¬ Countable (OmegaOne.{u}) := fun hcnt ↦
  not_le_of_gt Cardinal.aleph0_lt_aleph_one
    (mk_omegaOne.{u} ▸ Cardinal.mk_le_aleph0_iff.mpr hcnt)

private lemma isSuccLimit_omega_one :
    Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
  Cardinal.ord_aleph 1 ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma isSuccLimit_omega_two :
    Order.IsSuccLimit (Ordinal.omega 2 : Ordinal.{u}) :=
  Cardinal.ord_aleph 2 ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 2)

private lemma countable_lt_omegaOne (α : OmegaOne.{u}) :
    Countable {β : OmegaOne.{u} // β < α} := by
  have hlt : (toOrd1 α).card < Cardinal.aleph 1 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]
    exact toOrd1_lt α
  have hle : (toOrd1 α).card ≤ ℵ₀ := by
    have hsucc : Order.succ (ℵ₀ : Cardinal.{u}) = Cardinal.aleph 1 := by
      rw [← Cardinal.aleph_zero, Cardinal.succ_aleph]; norm_num
    exact Order.le_of_lt_succ (hsucc.symm ▸ hlt)
  have hinj : Function.Injective (fun p : {β : OmegaOne.{u} // β < α} ↦
      Ordinal.ToType.mk (o := toOrd1 α) ⟨toOrd1 p.1, toOrd1_lt_iff.mpr p.2⟩) := by
    intro p q hpq
    have h1 : toOrd1 p.1 = toOrd1 q.1 := by
      have := congrArg (Ordinal.ToType.mk (o := toOrd1 α)).symm hpq
      simpa using congrArg Subtype.val this
    have h2 : p.1 = q.1 := by
      apply (Ordinal.ToType.mk (o := (Ordinal.omega 1 : Ordinal.{u}))).symm.injective
      exact Subtype.ext h1
    exact Subtype.ext h2
  have hmk : #{β : OmegaOne.{u} // β < α} ≤ ℵ₀ :=
    (Cardinal.mk_le_of_injective hinj).trans ((Cardinal.mk_toType (toOrd1 α)).trans_le hle)
  exact Cardinal.mk_le_aleph0_iff.mp hmk

private lemma card_lt_omegaTwo_le_aleph_one (α : OmegaTwo.{u}) :
    #{β : OmegaTwo.{u} // β < α} ≤ Cardinal.aleph 1 := by
  have hlt : (toOrd2 α).card < Cardinal.aleph 2 := by
    rw [← Cardinal.lt_ord, Cardinal.ord_aleph]
    exact toOrd2_lt α
  have hle : (toOrd2 α).card ≤ Cardinal.aleph 1 :=
    Order.le_of_lt_succ (succ_aleph_one_eq_aleph_two.symm ▸ hlt)
  have hinj : Function.Injective (fun p : {β : OmegaTwo.{u} // β < α} ↦
      Ordinal.ToType.mk (o := toOrd2 α) ⟨toOrd2 p.1, toOrd2_lt_iff.mpr p.2⟩) := by
    intro p q hpq
    have h1 : toOrd2 p.1 = toOrd2 q.1 := by
      have := congrArg (Ordinal.ToType.mk (o := toOrd2 α)).symm hpq
      simpa using congrArg Subtype.val this
    have h2 : p.1 = q.1 := by
      apply (Ordinal.ToType.mk (o := (Ordinal.omega 2 : Ordinal.{u}))).symm.injective
      exact Subtype.ext h1
    exact Subtype.ext h2
  exact (Cardinal.mk_le_of_injective hinj).trans ((Cardinal.mk_toType (toOrd2 α)).trans_le hle)

private lemma iSup_lt_omega_one_of_countable {ι : Type u} [Countable ι]
    (f : ι → Ordinal.{u}) (hf : ∀ i, f i < Ordinal.omega 1) :
    (⨆ i, f i) < Ordinal.omega 1 := by
  rw [← Cardinal.ord_aleph]
  refine Ordinal.iSup_lt_of_lt_cof ?_ (fun i ↦ (Cardinal.ord_aleph 1).symm ▸ hf i)
  rw [Cardinal.isRegular_aleph_one.cof_ord]
  exact (Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_aleph_one

private lemma iSup_lt_omega_two_of_card_le_aleph_one {ι : Type u}
    (hι : #ι ≤ Cardinal.aleph 1) (f : ι → Ordinal.{u}) (hf : ∀ i, f i < Ordinal.omega 2) :
    (⨆ i, f i) < Ordinal.omega 2 := by
  rw [← Cardinal.ord_aleph]
  refine Ordinal.iSup_lt_of_lt_cof ?_ (fun i ↦ (Cardinal.ord_aleph 2).symm ▸ hf i)
  rw [isRegular_aleph_two.cof_ord]
  exact hι.trans_lt (Cardinal.aleph_lt_aleph.mpr (by norm_num))

private lemma le_iSup_ord {ι : Type u} (f : ι → Ordinal.{u}) (i : ι) :
    f i ≤ ⨆ j, f j := by
  exact Ordinal.le_iSup f i

private lemma iSup_le_ord {ι : Type u} (f : ι → Ordinal.{u}) {b : Ordinal.{u}}
    (hb : ∀ i, f i ≤ b) : (⨆ i, f i) ≤ b := by
  exact Ordinal.iSup_le hb

private lemma exists_bound_omegaTwo_of_countable {S : Set OmegaTwo.{u}} (hS : S.Countable) :
    ∃ η : OmegaTwo.{u}, ∀ s ∈ S, s < η := by
  have : Countable ↥S := hS.to_subtype
  have hcard : #↥S ≤ Cardinal.aleph 1 :=
    (Cardinal.mk_le_aleph0_iff.mpr this).trans (Cardinal.aleph0_le_aleph 1)
  let b : Ordinal.{u} := ⨆ s : ↥S, Order.succ (toOrd2 s.1)
  have hb_lt : b < Ordinal.omega 2 :=
    iSup_lt_omega_two_of_card_le_aleph_one hcard _ fun s ↦
      isSuccLimit_omega_two.succ_lt (toOrd2_lt s.1)
  refine ⟨ofOrd2 b hb_lt, fun s hs ↦ ?_⟩
  rw [← toOrd2_lt_iff, toOrd2_ofOrd2]
  exact (Order.lt_succ (toOrd2 s)).trans_le
    (le_iSup_ord (fun t : ↥S ↦ Order.succ (toOrd2 t.1)) ⟨s, hs⟩)

private lemma exists_unbounded_omega_two_of_countable_lt
    (C : OmegaTwo.{u} → Set OmegaTwo.{u})
    (hC_cnt : ∀ α, (C α).Countable)
    (hC_lt : ∀ α, ∀ δ ∈ C α, δ < α) :
    ∃ γ₀ : OmegaTwo.{u}, ∀ η : OmegaTwo.{u},
      ∃ α : OmegaTwo.{u}, η < α ∧ γ₀ < α ∧ ∀ δ ∈ C α, δ < γ₀ := by
  by_contra hno
  push Not at hno
  choose F hF_prop using hno
  let recStep : ∀ (ξ : OmegaOne.{u}),
      (∀ ζ : OmegaOne.{u}, ζ < ξ → OmegaTwo.{u}) → OmegaTwo.{u} := fun ξ ih ↦ by
    let b : Ordinal.{u} := ⨆ p : {ζ : OmegaOne.{u} // ζ < ξ},
      Order.succ (max (toOrd2 (ih p.1 p.2)) (toOrd2 (F (ih p.1 p.2))))
    have : Countable {ζ : OmegaOne.{u} // ζ < ξ} := countable_lt_omegaOne ξ
    have hcard : #{ζ : OmegaOne.{u} // ζ < ξ} ≤ Cardinal.aleph 1 :=
      (Cardinal.mk_le_aleph0_iff.mpr this).trans (Cardinal.aleph0_le_aleph 1)
    have hb_lt : b < Ordinal.omega 2 :=
      iSup_lt_omega_two_of_card_le_aleph_one hcard _ fun p ↦
        isSuccLimit_omega_two.succ_lt
          (max_lt (toOrd2_lt (ih p.1 p.2)) (toOrd2_lt (F (ih p.1 p.2))))
    exact ofOrd2 b hb_lt
  let β : OmegaOne.{u} → OmegaTwo.{u} := WellFounded.fix wellFounded_lt recStep
  have hβ_eq : ∀ ξ : OmegaOne.{u},
      toOrd2 (β ξ) = ⨆ p : {ζ : OmegaOne.{u} // ζ < ξ},
        Order.succ (max (toOrd2 (β p.1)) (toOrd2 (F (β p.1)))) := fun ξ ↦ by
    have hfix : β ξ = recStep ξ (fun ζ _ ↦ β ζ) := WellFounded.fix_eq _ _ ξ
    rw [hfix]
    exact toOrd2_ofOrd2 _
  have hβ_mono : ∀ {ζ ξ : OmegaOne.{u}}, ζ < ξ → β ζ < β ξ := fun {ζ ξ} hlt ↦ by
    rw [← toOrd2_lt_iff, hβ_eq ξ]
    exact ((le_max_left _ _).trans_lt (Order.lt_succ _)).trans_le
      (le_iSup_ord (fun p : {z : OmegaOne.{u} // z < ξ} ↦
        Order.succ (max (toOrd2 (β p.1)) (toOrd2 (F (β p.1))))) ⟨ζ, hlt⟩)
  have hF_lt_β : ∀ {ζ ξ : OmegaOne.{u}}, ζ < ξ → F (β ζ) < β ξ := fun {ζ ξ} hlt ↦ by
    rw [← toOrd2_lt_iff, hβ_eq ξ]
    exact ((le_max_right _ _).trans_lt (Order.lt_succ _)).trans_le
      (le_iSup_ord (fun p : {z : OmegaOne.{u} // z < ξ} ↦
        Order.succ (max (toOrd2 (β p.1)) (toOrd2 (F (β p.1))))) ⟨ζ, hlt⟩)
  let αstarOrd : Ordinal.{u} := ⨆ ξ : OmegaOne.{u}, toOrd2 (β ξ)
  have hαstar_lt : αstarOrd < Ordinal.omega 2 :=
    iSup_lt_omega_two_of_card_le_aleph_one mk_omegaOne.{u}.le _ fun ξ ↦ toOrd2_lt (β ξ)
  let αstar : OmegaTwo.{u} := ofOrd2 αstarOrd hαstar_lt
  have hβ_lt_αstar : ∀ ξ : OmegaOne.{u}, β ξ < αstar := fun ξ ↦ by
    let ξ' : OmegaOne.{u} := ofOrd1 (Order.succ (toOrd1 ξ))
      (isSuccLimit_omega_one.succ_lt (toOrd1_lt ξ))
    have hlt1 : ξ < ξ' := by
      rw [← toOrd1_lt_iff, toOrd1_ofOrd1]; exact Order.lt_succ _
    have hlt2 : toOrd2 (β ξ) < toOrd2 (β ξ') := toOrd2_lt_iff.mpr (hβ_mono hlt1)
    rw [← toOrd2_lt_iff, toOrd2_ofOrd2]
    exact hlt2.trans_le (le_iSup_ord _ ξ')
  have hlt_αstar_ex : ∀ δ : OmegaTwo.{u}, δ < αstar → ∃ ξ : OmegaOne.{u}, δ < β ξ := by
    intro δ hδ
    by_contra hall
    push Not at hall
    have hle : αstarOrd ≤ toOrd2 δ :=
      iSup_le_ord _ fun ξ ↦ toOrd2_le_iff.mpr (hall ξ)
    have hlt : toOrd2 δ < αstarOrd := by
      have := toOrd2_lt_iff.mpr hδ
      rwa [toOrd2_ofOrd2] at this
    exact not_le_of_gt hlt hle
  have : Countable ↥(C αstar) := (hC_cnt αstar).to_subtype
  have hpick : ∀ δ : ↥(C αstar), ∃ ξ : OmegaOne.{u}, δ.1 < β ξ :=
    fun δ ↦ hlt_αstar_ex δ.1 (hC_lt αstar δ.1 δ.2)
  choose idx hidx using hpick
  let ξ₀Ord : Ordinal.{u} := ⨆ δ : ↥(C αstar), toOrd1 (idx δ)
  have hξ₀_lt : ξ₀Ord < Ordinal.omega 1 :=
    iSup_lt_omega_one_of_countable _ fun δ ↦ toOrd1_lt (idx δ)
  let ξ₀ : OmegaOne.{u} := ofOrd1 ξ₀Ord hξ₀_lt
  let ξ₁ : OmegaOne.{u} := ofOrd1 (Order.succ ξ₀Ord) (isSuccLimit_omega_one.succ_lt hξ₀_lt)
  have hξ₀_lt_ξ₁ : ξ₀ < ξ₁ := by
    rw [← toOrd1_lt_iff, toOrd1_ofOrd1, toOrd1_ofOrd1]; exact Order.lt_succ _
  have hF_lt_αstar : F (β ξ₀) < αstar := (hF_lt_β hξ₀_lt_ξ₁).trans (hβ_lt_αstar ξ₁)
  obtain ⟨δ, hδ_mem, hδ_ge⟩ := hF_prop (β ξ₀) αstar hF_lt_αstar (hβ_lt_αstar ξ₀)
  have hidx_le : idx ⟨δ, hδ_mem⟩ ≤ ξ₀ := by
    rw [← toOrd1_le_iff, toOrd1_ofOrd1]
    exact le_iSup_ord (fun d : ↥(C αstar) ↦ toOrd1 (idx d)) ⟨δ, hδ_mem⟩
  have hβ_le : β (idx ⟨δ, hδ_mem⟩) ≤ β ξ₀ := by
    rcases eq_or_lt_of_le hidx_le with heq | hlt
    · rw [heq]
    · exact (hβ_mono hlt).le
  exact not_le_of_gt ((hidx ⟨δ, hδ_mem⟩).trans_le hβ_le) hδ_ge

private lemma exists_strictMono_omega_one_of_not_countable
    {S : Set OmegaTwo.{u}} (hS : ¬ S.Countable) :
    ∃ e : OmegaOne.{u} → OmegaTwo.{u}, StrictMono e ∧ ∀ ξ, e ξ ∈ S := by
  let recStep : ∀ (ξ : OmegaOne.{u}),
      (∀ ζ : OmegaOne.{u}, ζ < ξ → OmegaTwo.{u}) → OmegaTwo.{u} := fun ξ ih ↦ by
    let R : Set OmegaTwo.{u} := S \ Set.range (fun p : {ζ : OmegaOne.{u} // ζ < ξ} ↦ ih p.1 p.2)
    have hRne : R.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      have : Countable {ζ : OmegaOne.{u} // ζ < ξ} := countable_lt_omegaOne ξ
      exact hS ((Set.countable_range _).mono hemp)
    exact wellFounded_lt.min R hRne
  let e : OmegaOne.{u} → OmegaTwo.{u} := WellFounded.fix wellFounded_lt recStep
  have hRne : ∀ ξ : OmegaOne.{u},
      (S \ Set.range (fun p : {ζ : OmegaOne.{u} // ζ < ξ} ↦ e p.1)).Nonempty := fun ξ ↦ by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have : Countable {ζ : OmegaOne.{u} // ζ < ξ} := countable_lt_omegaOne ξ
    exact hS ((Set.countable_range _).mono hemp)
  have he_eq : ∀ ξ : OmegaOne.{u},
      e ξ = wellFounded_lt.min (S \ Set.range (fun p : {ζ : OmegaOne.{u} // ζ < ξ} ↦ e p.1))
        (hRne ξ) := fun ξ ↦ by
    have hfix : e ξ = recStep ξ (fun ζ _ ↦ e ζ) := WellFounded.fix_eq _ _ ξ
    exact hfix
  have he_mem_diff : ∀ ξ : OmegaOne.{u},
      e ξ ∈ S \ Set.range (fun p : {ζ : OmegaOne.{u} // ζ < ξ} ↦ e p.1) := fun ξ ↦ by
    rw [he_eq ξ]
    exact wellFounded_lt.min_mem _ (hRne ξ)
  refine ⟨e, fun ζ ξ hlt ↦ ?_, fun ξ ↦ (he_mem_diff ξ).1⟩
  have hsub : e ξ ∈ S \ Set.range (fun p : {η : OmegaOne.{u} // η < ζ} ↦ e p.1) := by
    refine ⟨(he_mem_diff ξ).1, ?_⟩
    rintro ⟨⟨η, hη⟩, heq⟩
    exact (he_mem_diff ξ).2 ⟨⟨η, hη.trans hlt⟩, heq⟩
  have hnot_lt : ¬ e ξ < e ζ := by
    rw [he_eq ζ]
    exact wellFounded_lt.not_lt_min _ hsub
  have hle : e ζ ≤ e ξ := le_of_not_gt hnot_lt
  have hne_val : e ζ ≠ e ξ := fun heq ↦ (he_mem_diff ξ).2 ⟨⟨ζ, hlt⟩, heq⟩
  exact lt_of_le_of_ne hle hne_val

end OrdinalHelpers

/-! ### Section 2: Case 1 — Non-Hereditarily-Lindelöf Compacta -/

namespace ContinuousMap

/-- If a compact Hausdorff space `K` fails `OpenUnionCountable K` (i.e. `K` is not hereditarily
Lindelöf), then `C(K, ℝ)` admits an `ω₁`-indexed semibiorthogonal system paired with Dirac
evaluation functionals. -/
theorem exists_omega_one_isSemibiorthogonal_of_not_openUnionCountable
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hnot : ¬ TopologicalSpace.OpenUnionCountable K) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (t : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → K),
      NormedSpace.IsSemibiorthogonal x (fun α ↦ ContinuousMap.evalCLM ℝ (t α)) := by
  unfold TopologicalSpace.OpenUnionCountable at hnot
  push Not at hnot
  obtain ⟨𝒰, h𝒰_open, h𝒰_nocnt⟩ := hnot
  have hstep : ∀ (𝒱 : Set (Set K)), 𝒱 ⊆ 𝒰 → 𝒱.Countable →
      ∃ p : K × Set K, p.2 ∈ 𝒰 ∧ p.1 ∈ p.2 ∧ p.1 ∉ ⋃₀ 𝒱 := by
    intro 𝒱 hsub hcnt
    have hne : ⋃₀ 𝒱 ≠ ⋃₀ 𝒰 := h𝒰_nocnt 𝒱 hsub hcnt
    have hsub_u : ⋃₀ 𝒱 ⊆ ⋃₀ 𝒰 := Set.sUnion_subset_sUnion hsub
    have hnot_sub : ¬ ⋃₀ 𝒰 ⊆ ⋃₀ 𝒱 := fun h ↦ hne (Set.Subset.antisymm hsub_u h)
    obtain ⟨t, ht_in, ht_out⟩ := Set.not_subset.mp hnot_sub
    obtain ⟨U, hU_mem, htU⟩ := Set.mem_sUnion.mp ht_in
    exact ⟨(t, U), hU_mem, htU, ht_out⟩
  let recStep : ∀ (α : OmegaOne.{u}),
      (∀ β : OmegaOne.{u}, β < α → {p : K × Set K // p.2 ∈ 𝒰 ∧ p.1 ∈ p.2}) →
      {p : K × Set K // p.2 ∈ 𝒰 ∧ p.1 ∈ p.2} := fun α ih ↦ by
    let 𝒱 : Set (Set K) :=
      Set.range (fun q : {β : OmegaOne.{u} // β < α} ↦ (ih q.1 q.2).1.2)
    have hsub : 𝒱 ⊆ 𝒰 := by
      rintro _ ⟨q, rfl⟩
      exact (ih q.1 q.2).2.1
    have : Countable {β : OmegaOne.{u} // β < α} := countable_lt_omegaOne α
    have hcnt : 𝒱.Countable := Set.countable_range _
    have hex := hstep 𝒱 hsub hcnt
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1⟩
  let pair : OmegaOne.{u} → {p : K × Set K // p.2 ∈ 𝒰 ∧ p.1 ∈ p.2} :=
    WellFounded.fix wellFounded_lt recStep
  have hpair_out : ∀ {α β : OmegaOne.{u}}, β < α → (pair α).1.1 ∉ (pair β).1.2 := by
    intro α β hlt hmem
    let 𝒱 : Set (Set K) := Set.range (fun q : {γ : OmegaOne.{u} // γ < α} ↦ (pair q.1).1.2)
    have hsub : 𝒱 ⊆ 𝒰 := by
      rintro _ ⟨q, rfl⟩
      exact (pair q.1).2.1
    have : Countable {γ : OmegaOne.{u} // γ < α} := countable_lt_omegaOne α
    have hcnt : 𝒱.Countable := Set.countable_range _
    have hex_spec := (hstep 𝒱 hsub hcnt).choose_spec
    have hdef : (pair α).1 = (hstep 𝒱 hsub hcnt).choose := by
      have hfix : pair α = recStep α (fun γ _ ↦ pair γ) := WellFounded.fix_eq _ _ α
      exact congrArg (fun z ↦ z.1) hfix
    refine hex_spec.2.2 ?_
    rw [← hdef]
    exact Set.mem_sUnion.mpr ⟨(pair β).1.2, ⟨⟨β, hlt⟩, rfl⟩, hmem⟩
  let t0 : OmegaOne.{u} → K := fun α ↦ (pair α).1.1
  let U : OmegaOne.{u} → Set K := fun α ↦ (pair α).1.2
  have hury : ∀ α : OmegaOne.{u}, ∃ x : C(K, ℝ),
      Set.EqOn x 0 (U α)ᶜ ∧ Set.EqOn x 1 {t0 α} ∧
      ∀ y : K, x y ∈ Set.Icc (0 : ℝ) 1 := fun α ↦ by
    have hclosed : IsClosed (U α)ᶜ := (h𝒰_open (U α) (pair α).2.1).isClosed_compl
    have hdisj : Disjoint (U α)ᶜ ({t0 α} : Set K) :=
      Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr (pair α).2.2)
    exact exists_continuous_zero_one_of_isClosed hclosed isClosed_singleton hdisj
  choose x0 hx0 hx1 hxIcc using hury
  let iso : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃o OmegaOne.{u} := Ordinal.ToType.mk
  refine ⟨fun α ↦ x0 (iso α), fun α ↦ t0 (iso α), ?_⟩
  rw [NormedSpace.isSemibiorthogonal_iff, NormedSpace.isHalfBiorthogonal_iff]
  refine ⟨⟨fun α ↦ ?_, fun α β hβα ↦ ?_⟩, fun α β _ ↦ ?_⟩
  · change x0 (iso α) (t0 (iso α)) = 1
    exact hx1 (iso α) (Set.mem_singleton (t0 (iso α)))
  · change x0 (iso β) (t0 (iso α)) = 0
    exact hx0 (iso β) (hpair_out (iso.strictMono hβα))
  · change 0 ≤ x0 (iso β) (t0 (iso α))
    exact (hxIcc (iso β) (t0 (iso α))).1

/-! ### Section 3: Length-`ω₂` Separating Sequence via Stone–Weierstrass -/

private lemma dense_adjoin_rat_eq_adjoin_real {K : Type u} [TopologicalSpace K] [CompactSpace K]
    (S : Set C(K, ℝ)) :
    closure (Algebra.adjoin ℚ S : Set C(K, ℝ)) =
      closure (Algebra.adjoin ℝ S : Set C(K, ℝ)) := by
  have hQ_sub :
      (Algebra.adjoin ℚ S : Set C(K, ℝ)) ⊆ (Algebra.adjoin ℝ S : Set C(K, ℝ)) := by
    intro f hf
    refine Algebra.adjoin_induction (fun g hg ↦ Algebra.subset_adjoin hg)
      (fun q ↦ ?_) (fun _ _ _ _ ih₁ ih₂ ↦ Subalgebra.add_mem _ ih₁ ih₂)
      (fun _ _ _ _ ih₁ ih₂ ↦ Subalgebra.mul_mem _ ih₁ ih₂) hf
    have hq : algebraMap ℚ C(K, ℝ) q = algebraMap ℝ C(K, ℝ) (q : ℝ) := by ext x; simp
    rw [hq]; exact Subalgebra.algebraMap_mem _ _
  refine Subset.antisymm (closure_mono hQ_sub) (isClosed_closure.closure_subset_iff.mpr ?_)
  intro f hf
  refine Algebra.adjoin_induction (fun g hg ↦ subset_closure (Algebra.subset_adjoin hg))
    (fun r ↦ ?_)
    (fun _ _ _ _ ih₁ ih₂ ↦
      (Subalgebra.topologicalClosure (Algebra.adjoin ℚ S)).add_mem ih₁ ih₂)
    (fun _ _ _ _ ih₁ ih₂ ↦
      (Subalgebra.topologicalClosure (Algebra.adjoin ℚ S)).mul_mem ih₁ ih₂) hf
  have hcont : Continuous (algebraMap ℝ C(K, ℝ)) :=
    Metric.continuous_iff.mpr fun r ε hε ↦
      ⟨ε, hε, fun s hrs ↦ (dist_lt_iff hε).mpr fun _ ↦ hrs⟩
  refine isClosed_closure.closure_subset_iff.mpr ?_
    (image_closure_subset_closure_image hcont ⟨r, Rat.denseRange_cast r, rfl⟩)
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  have hq : algebraMap ℝ C(K, ℝ) (q : ℝ) = algebraMap ℚ C(K, ℝ) q := by ext x; simp
  rw [hq]; exact subset_closure (Subalgebra.algebraMap_mem _ q)

private lemma exists_not_separated_of_card_le_aleph_one {K : Type u} [TopologicalSpace K]
    [CompactSpace K]
    (hd : Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ))
    (S : Set C(K, ℝ)) (hS : #S ≤ Cardinal.aleph 1) :
    ∃ a b : K, a ≠ b ∧ ∀ f ∈ S, f a = f b := by
  by_contra hsep_all
  push Not at hsep_all
  have hsep : (Algebra.adjoin ℝ S).SeparatesPoints := fun a b hab ↦ by
    obtain ⟨f, hfS, hfab⟩ := hsep_all a b hab
    exact ⟨f, ⟨f, Algebra.subset_adjoin hfS, rfl⟩, hfab⟩
  have hdenseQ : Dense (Algebra.adjoin ℚ S : Set C(K, ℝ)) := by
    rw [dense_iff_closure_eq, dense_adjoin_rat_eq_adjoin_real]
    exact congrArg SetLike.coe (subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep)
  have hinf : (ℵ₀ : Cardinal.{u}) ≤ Cardinal.aleph 1 := Cardinal.aleph0_le_aleph 1
  have hQ_card : Cardinal.lift.{u} #ℚ ≤ Cardinal.aleph 1 :=
    (Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0).trans hinf
  have hadj_card : #(Algebra.adjoin ℚ S) ≤ Cardinal.aleph 1 := by
    have hle := Algebra.lift_cardinalMk_adjoin_le ℚ S
    rw [Cardinal.lift_uzero, Cardinal.lift_uzero] at hle
    exact hle.trans (sup_le (sup_le hQ_card hS) hinf)
  exact not_le_of_gt hd ((topologicalDensity_le_card_of_dense hdenseQ).trans hadj_card)

private lemma exists_omega_two_separating_step {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K]
    (hd : Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ))
    (S : Set C(K, ℝ)) (hS : #S ≤ Cardinal.aleph 1) :
    ∃ t : K × K × C(K, ℝ),
      t.2.2 t.1 = 1 ∧ t.2.2 t.2.1 = 0 ∧ ∀ f ∈ S, f t.1 = f t.2.1 := by
  obtain ⟨a, b, hab, heq⟩ := exists_not_separated_of_card_le_aleph_one hd S hS
  have hdisj : Disjoint ({b} : Set K) ({a} : Set K) :=
    Set.disjoint_singleton.mpr hab.symm
  obtain ⟨g, hgb, hga, -⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton hdisj
  exact ⟨(a, b, g), hga (Set.mem_singleton a), hgb (Set.mem_singleton b), heq⟩

private lemma exists_omega_two_separating_sequence {K : Type u} [TopologicalSpace K]
    [CompactSpace K] [T2Space K]
    (hd : Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ)) :
    ∃ (a b : OmegaTwo.{u} → K) (g : OmegaTwo.{u} → C(K, ℝ)),
      (∀ α, g α (a α) = 1) ∧ (∀ α, g α (b α) = 0) ∧
      ∀ {α β : OmegaTwo.{u}}, β < α → g β (a α) = g β (b α) := by
  let recStep : ∀ (α : OmegaTwo.{u}),
      (∀ β : OmegaTwo.{u}, β < α → K × K × C(K, ℝ)) → K × K × C(K, ℝ) := by
    intro α ih
    let S : Set C(K, ℝ) := Set.range (fun p : {β : OmegaTwo.{u} // β < α} ↦ (ih p.1 p.2).2.2)
    have hcard : #S ≤ Cardinal.aleph 1 :=
      Cardinal.mk_range_le.trans (card_lt_omegaTwo_le_aleph_one α)
    exact (exists_omega_two_separating_step hd S hcard).choose
  let seq : OmegaTwo.{u} → K × K × C(K, ℝ) := WellFounded.fix wellFounded_lt recStep
  have hseq : ∀ α : OmegaTwo.{u},
      (seq α).2.2 (seq α).1 = 1 ∧ (seq α).2.2 (seq α).2.1 = 0 ∧
      ∀ {β : OmegaTwo.{u}}, β < α → (seq β).2.2 (seq α).1 = (seq β).2.2 (seq α).2.1 := by
    intro α
    let S : Set C(K, ℝ) := Set.range (fun p : {β : OmegaTwo.{u} // β < α} ↦ (seq p.1).2.2)
    have hcard : #S ≤ Cardinal.aleph 1 :=
      Cardinal.mk_range_le.trans (card_lt_omegaTwo_le_aleph_one α)
    have hspec := (exists_omega_two_separating_step hd S hcard).choose_spec
    have hdef : seq α = (exists_omega_two_separating_step hd S hcard).choose :=
      WellFounded.fix_eq _ _ α
    rw [hdef]
    refine ⟨hspec.1, hspec.2.1, fun {β} hlt ↦ ?_⟩
    exact hspec.2.2 (seq β).2.2 ⟨⟨β, hlt⟩, rfl⟩
  exact ⟨fun α ↦ (seq α).1, fun α ↦ (seq α).2.1, fun α ↦ (seq α).2.2,
    fun α ↦ (hseq α).1, fun α ↦ (hseq α).2.1, fun hlt ↦ (hseq _).2.2 hlt⟩

/-! ### Section 4: Countable Coordinate Reflection for Open Sets in Product Spaces -/

private lemma exists_countable_coord_support_of_isOpen_pi {K ι : Type u} [TopologicalSpace K]
    (hhl : TopologicalSpace.OpenUnionCountable K)
    (π : K → (ι → ℝ)) (hπ : Continuous π)
    {W : Set (ι → ℝ)} (hW : IsOpen W) :
    ∃ S : Set ι, S.Countable ∧
      ∀ x y : K, (∀ i ∈ S, π x i = π y i) → (π x ∈ W ↔ π y ∈ W) := by
  have hbox : ∀ z : ↥W, ∃ p : Finset ι × (ι → Set ℝ),
      (∀ i ∈ p.1, IsOpen (p.2 i) ∧ z.1 i ∈ p.2 i) ∧ Set.pi (p.1 : Set ι) p.2 ⊆ W := by
    intro z
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hW z.1 z.2
    exact ⟨(I, u), hu, hsub⟩
  choose box hbox_open hbox_sub using hbox
  let B : ↥W → Set (ι → ℝ) := fun z ↦ Set.pi (box z).1 (box z).2
  have hB_open : ∀ z : ↥W, IsOpen (B z) := fun z ↦
    isOpen_set_pi (box z).1.finite_toSet fun i hi ↦ (hbox_open z i hi).1
  have hB_mem : ∀ z : ↥W, z.1 ∈ B z := fun z i hi ↦ (hbox_open z i hi).2
  let 𝒰 : Set (Set K) := Set.range (fun z : ↥W ↦ π ⁻¹' B z)
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := by
    rintro _ ⟨z, rfl⟩
    exact (hB_open z).preimage hπ
  obtain ⟨𝒱, h𝒱_sub, h𝒱_cnt, h𝒱_eq⟩ := hhl 𝒰 h𝒰_open
  have hlift : ∀ V : ↥𝒱, ∃ z : ↥W, π ⁻¹' B z = V.1 := fun V ↦ h𝒱_sub V.2
  choose zv hzv using hlift
  have : Countable ↥𝒱 := h𝒱_cnt.to_subtype
  let S : Set ι := ⋃ V : ↥𝒱, ((box (zv V)).1 : Set ι)
  have hS_cnt : S.Countable := Set.countable_iUnion fun V ↦ (box (zv V)).1.finite_toSet.countable
  refine ⟨S, hS_cnt, fun x y hxy ↦ ?_⟩
  have himp : ∀ a b : K, (∀ i ∈ S, π a i = π b i) → π a ∈ W → π b ∈ W := by
    intro a b hab haW
    have ha_mem : a ∈ ⋃₀ 𝒰 := by
      refine Set.mem_sUnion.mpr ⟨π ⁻¹' B ⟨π a, haW⟩, ⟨⟨π a, haW⟩, rfl⟩, ?_⟩
      exact hB_mem ⟨π a, haW⟩
    rw [← h𝒱_eq] at ha_mem
    obtain ⟨V, hV_mem, haV⟩ := Set.mem_sUnion.mp ha_mem
    have haB : π a ∈ B (zv ⟨V, hV_mem⟩) := by
      have : a ∈ π ⁻¹' B (zv ⟨V, hV_mem⟩) := by rwa [hzv ⟨V, hV_mem⟩]
      exact this
    have hbB : π b ∈ B (zv ⟨V, hV_mem⟩) := fun i hi ↦ by
      have hiS : i ∈ S := Set.mem_iUnion.mpr ⟨⟨V, hV_mem⟩, hi⟩
      rw [← hab i hiS]
      exact haB i hi
    exact hbox_sub (zv ⟨V, hV_mem⟩) hbB
  exact ⟨himp x y hxy, himp y x fun i hi ↦ (hxy i hi).symm⟩

/-! ### Section 5: Case 2 — Biorthogonal Extraction under `OpenUnionCountable K` -/

/-- If `K : Type u` is a compact Hausdorff space satisfying `OpenUnionCountable K` (hereditarily
Lindelöf) and `ℵ₁ < d(C(K, ℝ))`, then `C(K, ℝ)` admits an `ω₁`-indexed continuous biorthogonal
system of the form `(g, δ_a - δ_b)`. -/
theorem exists_omega_one_isBiorthogonal_of_openUnionCountable_of_aleph_one_lt_density
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hhl : TopologicalSpace.OpenUnionCountable K)
    (hd : Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ)) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
      NormedSpace.IsBiorthogonal x f := by
  classical
  obtain ⟨a, b, g, hga, hgb, hgab⟩ := exists_omega_two_separating_sequence hd
  let proj : ∀ (α : OmegaTwo.{u}), K → ({γ : OmegaTwo.{u} // γ < α} → ℝ) :=
    fun α x γ ↦ g γ.1 x
  have hproj_cont : ∀ α : OmegaTwo.{u}, Continuous (proj α) := fun α ↦
    continuous_pi fun γ ↦ (g γ.1).continuous
  let Ppos : OmegaTwo.{u} → ℚ → K → Prop :=
    fun α q x ↦ ∃ w : K, proj α w = proj α x ∧ (q : ℝ) ≤ g α w
  let Pneg : OmegaTwo.{u} → ℚ → K → Prop :=
    fun α q x ↦ ∃ w : K, proj α w = proj α x ∧ g α w ≤ (q : ℝ)
  have hsupp_pos : ∀ (α : OmegaTwo.{u}) (q : ℚ),
      ∃ S : Set {γ : OmegaTwo.{u} // γ < α}, S.Countable ∧
      ∀ x y : K, (∀ γ ∈ S, proj α x γ = proj α y γ) →
        (Ppos α q x ↔ Ppos α q y) := by
    intro α q
    let F : Set K := {w : K | (q : ℝ) ≤ g α w}
    have hF_closed : IsClosed F := isClosed_le continuous_const (g α).continuous
    have hW_open : IsOpen (proj α '' F)ᶜ :=
      (hF_closed.isCompact.image (hproj_cont α)).isClosed.isOpen_compl
    obtain ⟨S, hS_cnt, hS_eq⟩ := exists_countable_coord_support_of_isOpen_pi hhl (proj α)
      (hproj_cont α) hW_open
    refine ⟨S, hS_cnt, fun x y hxy ↦ ?_⟩
    have hiff := hS_eq x y hxy
    have hmem : ∀ z : K, proj α z ∈ (proj α '' F)ᶜ ↔ ¬ Ppos α q z := fun z ↦
      ⟨fun h ⟨w, hwp, hwg⟩ ↦ h ⟨w, hwg, hwp⟩, fun h ⟨w, hwg, hwp⟩ ↦ h ⟨w, hwp, hwg⟩⟩
    rw [hmem x, hmem y] at hiff
    exact not_iff_not.mp hiff
  have hsupp_neg : ∀ (α : OmegaTwo.{u}) (q : ℚ),
      ∃ S : Set {γ : OmegaTwo.{u} // γ < α}, S.Countable ∧
      ∀ x y : K, (∀ γ ∈ S, proj α x γ = proj α y γ) →
        (Pneg α q x ↔ Pneg α q y) := by
    intro α q
    let F : Set K := {w : K | g α w ≤ (q : ℝ)}
    have hF_closed : IsClosed F := isClosed_le (g α).continuous continuous_const
    have hW_open : IsOpen (proj α '' F)ᶜ :=
      (hF_closed.isCompact.image (hproj_cont α)).isClosed.isOpen_compl
    obtain ⟨S, hS_cnt, hS_eq⟩ := exists_countable_coord_support_of_isOpen_pi hhl (proj α)
      (hproj_cont α) hW_open
    refine ⟨S, hS_cnt, fun x y hxy ↦ ?_⟩
    have hiff := hS_eq x y hxy
    have hmem : ∀ z : K, proj α z ∈ (proj α '' F)ᶜ ↔ ¬ Pneg α q z := fun z ↦
      ⟨fun h ⟨w, hwp, hwg⟩ ↦ h ⟨w, hwg, hwp⟩, fun h ⟨w, hwg, hwp⟩ ↦ h ⟨w, hwp, hwg⟩⟩
    rw [hmem x, hmem y] at hiff
    exact not_iff_not.mp hiff
  choose Spos hSpos_cnt hSpos_eq using hsupp_pos
  choose Sneg hSneg_cnt hSneg_eq using hsupp_neg
  let C : OmegaTwo.{u} → Set OmegaTwo.{u} := fun α ↦
    ⋃ q : ℚ, Subtype.val '' (Spos α q ∪ Sneg α q)
  have hC_cnt : ∀ α, (C α).Countable := fun α ↦
    Set.countable_iUnion fun q ↦ ((hSpos_cnt α q).union (hSneg_cnt α q)).image _
  have hC_lt : ∀ α, ∀ δ ∈ C α, δ < α := fun α δ hδ ↦ by
    simp only [C, Set.mem_iUnion, Set.mem_image] at hδ
    obtain ⟨_, γ, -, rfl⟩ := hδ
    exact γ.2
  obtain ⟨γ₀, hT_unb⟩ := exists_unbounded_omega_two_of_countable_lt C hC_cnt hC_lt
  have hP_transfer : ∀ {α : OmegaTwo.{u}}, (∀ δ ∈ C α, δ < γ₀) →
      ∀ {x y : K}, (∀ δ : OmegaTwo.{u}, δ < γ₀ → g δ x = g δ y) →
      ∀ q : ℚ, (Ppos α q x ↔ Ppos α q y) ∧ (Pneg α q x ↔ Pneg α q y) := by
    intro α hαC x y hxy q
    refine ⟨hSpos_eq α q x y fun γ hγ ↦ ?_, hSneg_eq α q x y fun γ hγ ↦ ?_⟩
    · have hmemC : γ.1 ∈ C α := by
        simp only [C, Set.mem_iUnion, Set.mem_image]
        exact ⟨q, γ, Or.inl hγ, rfl⟩
      exact hxy γ.1 (hαC γ.1 hmemC)
    · have hmemC : γ.1 ∈ C α := by
        simp only [C, Set.mem_iUnion, Set.mem_image]
        exact ⟨q, γ, Or.inr hγ, rfl⟩
      exact hxy γ.1 (hαC γ.1 hmemC)
  let badSet : K → Set OmegaTwo.{u} := fun x₀ ↦
    {α : OmegaTwo.{u} | γ₀ < α ∧ (∀ δ ∈ C α, δ < γ₀) ∧
      ∃ p q : ℚ, p < q ∧ Pneg α p x₀ ∧ Ppos α q x₀}
  have hbad_cnt : ∀ x₀ : K, (badSet x₀).Countable := by
    intro x₀
    by_contra hunc
    let A : ℚ × ℚ → Set OmegaTwo.{u} := fun pq ↦
      {α : OmegaTwo.{u} | γ₀ < α ∧ (∀ δ ∈ C α, δ < γ₀) ∧
        pq.1 < pq.2 ∧ Pneg α pq.1 x₀ ∧ Ppos α pq.2 x₀}
    have hcov : badSet x₀ ⊆ ⋃ pq : ℚ × ℚ, A pq := by
      rintro α ⟨hγ, hCsub, p, q, hpq, hneg, hpos⟩
      exact Set.mem_iUnion.mpr ⟨(p, q), hγ, hCsub, hpq, hneg, hpos⟩
    have hex_pq : ∃ pq : ℚ × ℚ, ¬ (A pq).Countable := by
      by_contra hall
      push Not at hall
      exact hunc ((Set.countable_iUnion hall).mono hcov)
    obtain ⟨⟨p, q⟩, hApq_unc⟩ := hex_pq
    obtain ⟨e, he_mono, he_mem⟩ := exists_strictMono_omega_one_of_not_countable hApq_unc
    have hγ_lt_e : ∀ ξ : OmegaOne.{u}, γ₀ < e ξ := fun ξ ↦ (he_mem ξ).1
    have hC_sub_e : ∀ ξ : OmegaOne.{u}, ∀ δ ∈ C (e ξ), δ < γ₀ := fun ξ ↦ (he_mem ξ).2.1
    have h0_lt : (0 : Ordinal.{u}) < Ordinal.omega 1 := by
      rw [← Cardinal.ord_aleph]
      exact (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).bot_lt
    have hpq : p < q := (he_mem (ofOrd1 0 h0_lt)).2.2.1
    have hneg_e : ∀ ξ : OmegaOne.{u}, Pneg (e ξ) p x₀ := fun ξ ↦ (he_mem ξ).2.2.2.1
    have hpos_e : ∀ ξ : OmegaOne.{u}, Ppos (e ξ) q x₀ := fun ξ ↦ (he_mem ξ).2.2.2.2
    let F₀ : Set K := {y : K | ∀ δ : OmegaTwo.{u}, δ < γ₀ → g δ y = g δ x₀}
    have hF₀_closed : IsClosed F₀ := by
      have : F₀ = ⋂ δ : {δ : OmegaTwo.{u} // δ < γ₀}, {y : K | g δ.1 y = g δ.1 x₀} := by
        ext y; simp [F₀]
      rw [this]
      exact isClosed_iInter fun δ ↦ isClosed_eq (g δ.1).continuous continuous_const
    let Z : OmegaOne.{u} → Bool → Set K := fun ξ flag ↦
      if flag then {y : K | (q : ℝ) ≤ g (e ξ) y} else {y : K | g (e ξ) y ≤ (p : ℝ)}
    have hZ_closed : ∀ ξ flag, IsClosed (Z ξ flag) := fun ξ flag ↦ by
      cases flag with
      | false => exact isClosed_le (g (e ξ)).continuous continuous_const
      | true => exact isClosed_le continuous_const (g (e ξ)).continuous
    have hfip : ∀ (n : ℕ) (I : Finset OmegaOne.{u}), I.card = n →
        ∀ σ : OmegaOne.{u} → Bool, (F₀ ∩ ⋂ ξ ∈ I, Z ξ (σ ξ)).Nonempty := by
      intro n
      induction n with
      | zero =>
        intro I hcard σ
        rw [Finset.card_eq_zero.mp hcard]
        exact ⟨x₀, fun _ _ ↦ rfl, by simp⟩
      | succ n ih =>
        intro I hcard σ
        have hIne : I.Nonempty := Finset.card_pos.mp (hcard ▸ Nat.succ_pos n)
        let ξstar : OmegaOne.{u} := I.max' hIne
        have hξstar_mem : ξstar ∈ I := Finset.max'_mem I hIne
        let I' : Finset OmegaOne.{u} := I.erase ξstar
        have hI'_card : I'.card = n := by
          rw [Finset.card_erase_of_mem hξstar_mem, hcard, Nat.add_sub_cancel]
        obtain ⟨y, hyF₀, hyI'⟩ := ih I' hI'_card σ
        have htrans := hP_transfer (hC_sub_e ξstar) (x := x₀) (y := y)
          (fun δ hδ ↦ (hyF₀ δ hδ).symm)
        have hpick_w : ∃ w : K, proj (e ξstar) w = proj (e ξstar) y ∧
            w ∈ Z ξstar (σ ξstar) := by
          cases hflag : σ ξstar with
          | true =>
            obtain ⟨w, hwproj, hwg⟩ := (htrans q).1.mp (hpos_e ξstar)
            exact ⟨w, hwproj, by simp [Z, hwg]⟩
          | false =>
            obtain ⟨w, hwproj, hwg⟩ := (htrans p).2.mp (hneg_e ξstar)
            exact ⟨w, hwproj, by simp [Z, hwg]⟩
        obtain ⟨w, hwproj, hwZ⟩ := hpick_w
        have hw_eq_lt : ∀ {δ : OmegaTwo.{u}}, δ < e ξstar → g δ w = g δ y :=
          fun {δ} hδ ↦ congrFun hwproj ⟨δ, hδ⟩
        refine ⟨w, fun δ hδ ↦ ?_, ?_⟩
        · rw [hw_eq_lt (hδ.trans (hγ_lt_e ξstar))]
          exact hyF₀ δ hδ
        · rw [Set.mem_iInter]
          intro ξ
          rw [Set.mem_iInter]
          intro hξI
          by_cases heq : ξ = ξstar
          · subst heq; exact hwZ
          · have hξ_lt : ξ < ξstar := lt_of_le_of_ne (Finset.le_max' I ξ hξI) heq
            have hξI' : ξ ∈ I' := Finset.mem_erase.mpr ⟨heq, hξI⟩
            have hyξ : y ∈ Z ξ (σ ξ) := by
              rw [Set.mem_iInter] at hyI'
              exact Set.mem_iInter.mp (hyI' ξ) hξI'
            have hge : g (e ξ) w = g (e ξ) y := hw_eq_lt (he_mono hξ_lt)
            cases hflag : σ ξ with
            | true =>
              simp only [Z, hflag, ↓reduceIte, Set.mem_ofPred_eq] at hyξ ⊢
              rwa [hge]
            | false =>
              simp only [Z, hflag, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hyξ ⊢
              rwa [hge]
    have hex_y : ∀ η : OmegaOne.{u}, ∃ y : K,
        (q : ℝ) ≤ g (e η) y ∧
        ∀ ξ : OmegaOne.{u}, ξ ≠ η → g (e ξ) y ≤ (p : ℝ) := by
      intro η
      let σ : OmegaOne.{u} → Bool := fun ξ ↦ decide (ξ = η)
      let Fam : OmegaOne.{u} → Set K := fun ξ ↦ F₀ ∩ Z ξ (σ ξ)
      have hFam_closed : ∀ ξ, IsClosed (Fam ξ) :=
        fun ξ ↦ hF₀_closed.inter (hZ_closed ξ (σ ξ))
      have hne_inter : (⋂ ξ : OmegaOne.{u}, Fam ξ).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hcovU : Set.univ ⊆ ⋃ ξ : OmegaOne.{u}, (Fam ξ)ᶜ := by
          intro x _
          by_contra hx
          rw [Set.mem_iUnion] at hx
          push Not at hx
          have : x ∈ ⋂ ξ : OmegaOne.{u}, Fam ξ :=
            Set.mem_iInter.mpr fun ξ ↦ not_not.mp (hx ξ)
          rw [hemp] at this
          exact this
        obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun ξ ↦ (Fam ξ)ᶜ)
          (fun ξ ↦ (hFam_closed ξ).isOpen_compl) hcovU
        obtain ⟨y, hyF₀, hyI⟩ := hfip I.card I rfl σ
        have hycov := hI (Set.mem_univ y)
        simp only [Set.mem_iUnion, Set.mem_compl_iff] at hycov
        obtain ⟨ξ, hξI, hnot⟩ := hycov
        have hyZ : y ∈ Z ξ (σ ξ) := Set.mem_iInter.mp (Set.mem_iInter.mp hyI ξ) hξI
        exact hnot ⟨hyF₀, hyZ⟩
      obtain ⟨y, hy⟩ := hne_inter
      refine ⟨y, ?_, fun ξ hne ↦ ?_⟩
      · have hmem := (Set.mem_iInter.mp hy η).2
        simpa [Z, σ] using hmem
      · have hmem := (Set.mem_iInter.mp hy ξ).2
        simpa [Z, σ, hne] using hmem
    choose y hy_ge hy_le using hex_y
    let U : OmegaOne.{u} → Set K := fun η ↦ {z : K | (p : ℝ) < g (e η) z}
    have hU_open : ∀ η, IsOpen (U η) := fun η ↦
      isOpen_lt continuous_const (g (e η)).continuous
    have hpq_real : (p : ℝ) < (q : ℝ) := Rat.cast_lt.mpr hpq
    have hy_in : ∀ η, y η ∈ U η := fun η ↦ hpq_real.trans_le (hy_ge η)
    have hy_out : ∀ {ξ η}, ξ ≠ η → y η ∉ U ξ := fun {ξ η} hne hmem ↦
      not_le_of_gt hmem (hy_le η ξ hne)
    let 𝒰 : Set (Set K) := Set.range U
    have h𝒰_open : ∀ W ∈ 𝒰, IsOpen W := by
      rintro _ ⟨η, rfl⟩
      exact hU_open η
    obtain ⟨𝒱, h𝒱_sub, h𝒱_cnt, h𝒱_eq⟩ := hhl 𝒰 h𝒰_open
    have hU_mem : ∀ η : OmegaOne.{u}, U η ∈ 𝒱 := fun η ↦ by
      have hmem : y η ∈ ⋃₀ 𝒰 := Set.mem_sUnion.mpr ⟨U η, ⟨η, rfl⟩, hy_in η⟩
      rw [← h𝒱_eq] at hmem
      obtain ⟨V, hV_mem, hyV⟩ := Set.mem_sUnion.mp hmem
      obtain ⟨ξ, rfl⟩ := h𝒱_sub hV_mem
      have heq : ξ = η := by
        by_contra hne
        exact hy_out hne hyV
      rwa [← heq]
    have hinj : Function.Injective (fun η : OmegaOne.{u} ↦ (⟨U η, hU_mem η⟩ : ↥𝒱)) := by
      intro η₁ η₂ heq
      have hUeq : U η₁ = U η₂ := congrArg Subtype.val heq
      by_contra hne
      have : y η₁ ∈ U η₂ := hUeq ▸ hy_in η₁
      exact hy_out (Ne.symm hne) this
    have : Countable ↥𝒱 := h𝒱_cnt.to_subtype
    exact not_countable_omegaOne hinj.countable
  -- Extract a strictly increasing ω₁-sequence in T avoiding earlier `badSet (a (β η))`.
  have hnext : ∀ (S : Set OmegaTwo.{u}), S.Countable →
      ∃ α : OmegaTwo.{u}, γ₀ < α ∧ (∀ δ ∈ C α, δ < γ₀) ∧ ∀ s ∈ S, s < α := by
    intro S hScnt
    obtain ⟨η, hη⟩ := exists_bound_omegaTwo_of_countable hScnt
    obtain ⟨α, hη_lt_α, hγ₀_lt_α, hC_sub⟩ := hT_unb η
    exact ⟨α, hγ₀_lt_α, hC_sub, fun s hs ↦ (hη s hs).trans hη_lt_α⟩
  let recStep : ∀ (ξ : OmegaOne.{u}),
      (∀ η : OmegaOne.{u}, η < ξ → OmegaTwo.{u}) → OmegaTwo.{u} := fun ξ ih ↦ by
    let S : Set OmegaTwo.{u} :=
      ⋃ p : {η : OmegaOne.{u} // η < ξ}, insert (ih p.1 p.2) (badSet (a (ih p.1 p.2)))
    have : Countable {η : OmegaOne.{u} // η < ξ} := countable_lt_omegaOne ξ
    have hScnt : S.Countable := Set.countable_iUnion fun p ↦ (hbad_cnt (a (ih p.1 p.2))).insert _
    exact (hnext S hScnt).choose
  let β : OmegaOne.{u} → OmegaTwo.{u} := WellFounded.fix wellFounded_lt recStep
  have hβ_spec : ∀ ξ : OmegaOne.{u},
      γ₀ < β ξ ∧ (∀ δ ∈ C (β ξ), δ < γ₀) ∧
      ∀ {η : OmegaOne.{u}}, η < ξ → β η < β ξ ∧ β ξ ∉ badSet (a (β η)) := by
    intro ξ
    let S : Set OmegaTwo.{u} :=
      ⋃ p : {η : OmegaOne.{u} // η < ξ}, insert (β p.1) (badSet (a (β p.1)))
    have : Countable {η : OmegaOne.{u} // η < ξ} := countable_lt_omegaOne ξ
    have hScnt : S.Countable := Set.countable_iUnion fun p ↦ (hbad_cnt (a (β p.1))).insert _
    have hspec := (hnext S hScnt).choose_spec
    have hdef : β ξ = (hnext S hScnt).choose := WellFounded.fix_eq _ _ ξ
    rw [hdef]
    refine ⟨hspec.1, hspec.2.1, fun {η} hlt ↦ ?_⟩
    refine ⟨hspec.2.2 (β η) ?_, fun hmem ↦ ?_⟩
    · exact Set.mem_iUnion.mpr ⟨⟨η, hlt⟩, Set.mem_insert _ _⟩
    · have hmemS : (hnext S hScnt).choose ∈ S :=
        Set.mem_iUnion.mpr ⟨⟨η, hlt⟩, Set.mem_insert_of_mem _ hmem⟩
      exact lt_irrefl _ (hspec.2.2 _ hmemS)
  let iso : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) ≃o OmegaOne.{u} := Ordinal.ToType.mk
  let x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ) := fun ξ ↦ g (β (iso ξ))
  let f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ) := fun ξ ↦
    ContinuousMap.evalCLM ℝ (a (β (iso ξ))) - ContinuousMap.evalCLM ℝ (b (β (iso ξ)))
  refine ⟨x, f, NormedSpace.isBiorthogonal_iff.mpr ⟨fun ξ ↦ ?_, fun ξ η hne ↦ ?_⟩⟩
  · change g (β (iso ξ)) (a (β (iso ξ))) - g (β (iso ξ)) (b (β (iso ξ))) = 1
    rw [hga (β (iso ξ)), hgb (β (iso ξ)), sub_zero]
  · change g (β (iso η)) (a (β (iso ξ))) - g (β (iso η)) (b (β (iso ξ))) = 0
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : iso ξ < iso η := iso.strictMono hlt
      have hβξ_gt : γ₀ < β (iso ξ) := (hβ_spec (iso ξ)).1
      have hβη_gt : γ₀ < β (iso η) := (hβ_spec (iso η)).1
      have hβη_C : ∀ δ ∈ C (β (iso η)), δ < γ₀ := (hβ_spec (iso η)).2.1
      have hnot_bad : β (iso η) ∉ badSet (a (β (iso ξ))) := ((hβ_spec (iso η)).2.2 hlt').2
      have hagree : ∀ δ : OmegaTwo.{u}, δ < γ₀ →
          g δ (a (β (iso ξ))) = g δ (b (β (iso ξ))) :=
        fun δ hδ ↦ hgab (hδ.trans hβξ_gt)
      have heq_val : g (β (iso η)) (a (β (iso ξ))) = g (β (iso η)) (b (β (iso ξ))) := by
        by_contra hneq
        rcases lt_or_gt_of_ne hneq with hlt_v | hgt_v
        · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hlt_v
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
          have hPneg : Pneg (β (iso η)) p (a (β (iso ξ))) := ⟨a (β (iso ξ)), rfl, hp1.le⟩
          have hPpos_b : Ppos (β (iso η)) q (b (β (iso ξ))) := ⟨b (β (iso ξ)), rfl, hq2.le⟩
          have hPpos_a : Ppos (β (iso η)) q (a (β (iso ξ))) :=
            ((hP_transfer hβη_C hagree q).1).mpr hPpos_b
          exact hnot_bad ⟨hβη_gt, hβη_C, p, q, Rat.cast_lt.mp hq1, hPneg, hPpos_a⟩
        · obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hgt_v
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hp2
          have hPneg_b : Pneg (β (iso η)) p (b (β (iso ξ))) := ⟨b (β (iso ξ)), rfl, hp1.le⟩
          have hPneg_a : Pneg (β (iso η)) p (a (β (iso ξ))) :=
            ((hP_transfer hβη_C hagree p).2).mpr hPneg_b
          have hPpos_a : Ppos (β (iso η)) q (a (β (iso ξ))) := ⟨a (β (iso ξ)), rfl, hq2.le⟩
          exact hnot_bad ⟨hβη_gt, hβη_C, p, q, Rat.cast_lt.mp hq1, hPneg_a, hPpos_a⟩
      rw [heq_val, sub_self]
    · have hlt_β : β (iso η) < β (iso ξ) := ((hβ_spec (iso ξ)).2.2 (iso.strictMono hgt)).1
      rw [hgab hlt_β, sub_self]

/-! ### Section 6: Unified ZFC Theorem -/

/-- **Todorcevic's ZFC Semibiorthogonal Density Theorem**: unconditionally in ZFC (formalized in
standard Lean axioms), for every
compact Hausdorff space `K : Type u` satisfying `ℵ₁ < d(C(K, ℝ))`, `C(K, ℝ)` admits an
`ω₁`-indexed semibiorthogonal system. -/
theorem exists_omega_one_isSemibiorthogonal_of_aleph_one_lt_density
    (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (hd : Cardinal.aleph 1 < TopologicalSpace.topologicalDensity C(K, ℝ)) :
    ∃ (x : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → C(K, ℝ))
      (f : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → StrongDual ℝ C(K, ℝ)),
      NormedSpace.IsSemibiorthogonal x f := by
  by_cases hhl : TopologicalSpace.OpenUnionCountable K
  · obtain ⟨x, f, hbi⟩ :=
      exists_omega_one_isBiorthogonal_of_openUnionCountable_of_aleph_one_lt_density K hhl hd
    exact ⟨x, f, hbi.isSemibiorthogonal⟩
  · obtain ⟨x, t, hsemi⟩ := exists_omega_one_isSemibiorthogonal_of_not_openUnionCountable K hhl
    exact ⟨x, fun α ↦ ContinuousMap.evalCLM ℝ (t α), hsemi⟩

end ContinuousMap
