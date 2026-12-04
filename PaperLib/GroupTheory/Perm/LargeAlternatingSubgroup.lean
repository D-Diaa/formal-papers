module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import PaperLib.GroupTheory.Perm.AlternatingStabilizer

import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import PaperLib.GroupTheory.Perm.TransitiveIndexBounds

/-!
# Jordan–Liebeck Large-Subgroup Classification for Alternating Groups

This module proves the Jordan–Liebeck classification of large subgroups of finite alternating
groups (`n ≥ 10`, `1 ≤ r`, `3 r < n`, `[A_n : K] < choose n r` implies
`(A_n)_{(Δ)} ≤ K ≤ (A_n)_{Δ}` for some `|Δ| < r`), unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `PaperLib.GroupTheory.jordanLiebeck_base_r_eq_one`: base case `r = 1` for `n ≥ 5`.
- `PaperLib.GroupTheory.jordanLiebeck_alternating_large_subgroup`: full Jordan–Liebeck theorem
  for `n ≥ 10`, `1 ≤ r`, `3 r < n`.
- `PaperLib.GroupTheory.not_jordanLiebeck_at_choose_two`: sharpness at `r = 2` via the setwise
  pair stabilizer `(A_n)_{{a, b}}`.

## References

- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Theorems 3.3B and 5.2A.
- M. W. Liebeck, "On minimal degrees and base sizes of primitive permutation groups", *Archiv der
  Mathematik* 43(1):11–15, 1984.
-/

public section

namespace PaperLib.GroupTheory

open Equiv

private lemma swap_mul_swap_mem_alt {α : Type*} [Fintype α] [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hcd : c ≠ d) : swap a b * swap c d ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hab, Perm.sign_swap hcd]; decide

private theorem index_setwiseStabAlt_of_pos_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Fintype.card α) {Δ : Finset α} (hpos : 1 ≤ Δ.card) (hlt : Δ.card < Fintype.card α) :
    (setwiseStabAlt Δ).index = (Fintype.card α).choose Δ.card := by
  have hcompl_card : (Δᶜ : Finset α).card = Fintype.card α - Δ.card := by
    have := Finset.card_add_card_compl Δ; omega
  by_cases h1 : Δ.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have hEq : setwiseStabAlt ({x} : Finset α) = pointwiseStabAlt ({x} : Finset α) := by
      ext g; simp only [mem_setwiseStabAlt_iff, mem_pointwiseStabAlt_iff, Finset.mem_singleton]
      exact ⟨fun h u hu => hu.symm ▸ h x rfl, fun h u hu => hu.symm ▸ h x rfl⟩
    rw [hEq, index_pointwiseStabAlt ({x} : Finset α)
      (by rw [hcompl_card, Finset.card_singleton]; omega)]
    simp [Nat.choose_one_right]
  · by_cases hnm1 : Δ.card = Fintype.card α - 1
    · have hc1 : (Δᶜ : Finset α).card = 1 := by omega
      have hEq : setwiseStabAlt Δ = setwiseStabAlt (Δᶜ : Finset α) := by
        ext g
        simp only [mem_setwiseStabAlt_iff]
        constructor
        · intro h x hx
          have h' : g.1 ∈ setwiseStabPerm Δ := h
          exact Finset.mem_compl.mpr fun hmem =>
            Finset.mem_compl.mp hx ((mem_setwiseStabPerm_iff_compl.mp h' x).mp hmem)
        · intro h x hx
          have h' : g.1 ∈ setwiseStabPerm (Δᶜ : Finset α) := h
          by_contra hnot
          exact (Finset.mem_compl.mp ((mem_setwiseStabPerm_iff_compl.mp h' x).mp
            (Finset.mem_compl.mpr hnot))) hx
      rw [hEq]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
      rw [hx]
      have hEq2 : setwiseStabAlt ({x} : Finset α) = pointwiseStabAlt ({x} : Finset α) := by
        ext g; simp only [mem_setwiseStabAlt_iff, mem_pointwiseStabAlt_iff, Finset.mem_singleton]
        exact ⟨fun h u hu => hu.symm ▸ h x rfl, fun h u hu => hu.symm ▸ h x rfl⟩
      rw [hEq2, index_pointwiseStabAlt ({x} : Finset α) (by
        have := Finset.card_add_card_compl ({x} : Finset α); simp at this; omega)]
      simp only [Finset.card_singleton, Nat.descFactorial_one]
      rw [hnm1, Nat.choose_symm_of_eq_add (by omega : Fintype.card α = Fintype.card α - 1 + 1),
        Nat.choose_one_right]
    · exact index_setwiseStabAlt Δ (by omega) (by omega)

/-- Zero-axiom base case (`r = 1`): for `n ≥ 5`, any `K ≤ A_n` with `K.index < n` equals `⊤`,
hence satisfies the Jordan–Liebeck conclusion with `Δ = ∅`. -/
theorem jordanLiebeck_base_r_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Fintype.card α) {K : Subgroup (alternatingGroup α)}
    (hidx : K.index < (Fintype.card α).choose 1) :
    ∃ Δ : Finset α, Δ.card < 1 ∧ pointwiseStabAlt Δ ≤ K ∧ K ≤ setwiseStabAlt Δ := by
  rw [Nat.choose_one_right] at hidx
  have hK : K = ⊤ := by
    by_contra hne
    have := card_le_index_of_ne_top_alternating h5 hne
    omega
  refine ⟨∅, by simp, ?_, ?_⟩
  · rw [hK]; exact le_top
  · intro g _ x hx; exact (Finset.notMem_empty x hx).elim

private theorem jordanLiebeck_alternating_large_subgroup_nine :
    ∀ (n : ℕ), 9 ≤ n →
      ∀ {α : Type*} [Fintype α] [DecidableEq α], Fintype.card α = n →
      ∀ {r : ℕ}, 1 ≤ r → 3 * r < n →
      ∀ {K : Subgroup (alternatingGroup α)}, K.index < n.choose r →
      ∃ Δ : Finset α, Δ.card < r ∧ pointwiseStabAlt Δ ≤ K ∧ K ≤ setwiseStabAlt Δ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn9 α _ _ hcard r hr1 hr3 K hidx
    by_cases hKtop : K = ⊤
    · refine ⟨∅, by simp; omega, by rw [hKtop]; exact le_top, fun _ _ x hx =>
        (Finset.notMem_empty x hx).elim⟩
    · by_cases hr_one : r = 1
      · subst hr_one
        exact jordanLiebeck_base_r_eq_one (by omega) (by rwa [hcard])
      · let G : Subgroup (Perm α) := K.map (alternatingGroup α).subtype
        by_cases htrans : MulAction.IsPretransitive G α
        · exfalso
          have hge := transitive_index_ge_choose (r := r) (by omega) (by omega) hKtop htrans
          rw [hcard] at hge
          omega
        · have hinv_avoid : ∀ U : Finset α,
              (∀ g ∈ K, ∀ x ∈ U, (g : Perm α) x ∈ U) →
              U.card < r ∨ n - r < U.card := by
            intro U hU
            by_contra hmid; push Not at hmid
            have hKstab : K ≤ setwiseStabAlt U := fun g hg x hx => hU g hg x hx
            have hidx_le : (setwiseStabAlt U).index ≤ K.index :=
              Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 => by
                have := Subgroup.index_mul_card K; rw [h0, zero_mul] at this
                exact Fintype.card_ne_zero (Nat.card_eq_fintype_card.symm.trans this.symm))
                (Subgroup.index_dvd_of_le hKstab)
            have hstab_eq : (setwiseStabAlt U).index = n.choose U.card := by
              rw [← hcard]
              exact index_setwiseStabAlt_of_pos_of_lt (by omega) (by omega) (by omega)
            have hch_ge : n.choose r ≤ n.choose U.card := by
              by_cases hhalf : U.card ≤ n / 2
              · exact choose_mono_le_half hmid.1 hhalf
              · rw [← Nat.choose_symm (by omega : U.card ≤ n)]
                exact choose_mono_le_half (by omega) (by omega)
            omega
          let orbOf : α → Finset α :=
            fun x => Finset.univ.filter fun y => ∃ g ∈ K, (g : Perm α) x = y
          have horb_inv : ∀ x : α, ∀ g ∈ K, ∀ y ∈ orbOf x, (g : Perm α) y ∈ orbOf x := by
            intro x g hg y hy
            obtain ⟨h, hh, rfl⟩ := (Finset.mem_filter.mp hy).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g * h, K.mul_mem hg hh, rfl⟩
          have horb_self : ∀ x : α, x ∈ orbOf x := fun x =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, K.one_mem, rfl⟩
          have hex_big : ∃ x₀ : α, r ≤ (orbOf x₀).card := by
            by_contra hall; push Not at hall
            let orbs : Finset (Finset α) := Finset.univ.image orbOf
            have hcov_univ : orbs.biUnion id = Finset.univ := by
              ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
              exact ⟨orbOf x, Finset.mem_image_of_mem _ (Finset.mem_univ _), horb_self x⟩
            have hstep : ∀ T : Finset (Finset α), T ⊆ orbs →
                r ≤ (T.biUnion id).card →
                ∃ T' ⊆ T, r ≤ (T'.biUnion id).card ∧ (T'.biUnion id).card < 2 * r := by
              intro T
              induction T using Finset.induction_on with
              | empty => intro _ h; simp at h; omega
              | @insert O S hOS ihT =>
                intro hsub hge
                by_cases hS : r ≤ (S.biUnion id).card
                · obtain ⟨T', hT'S, h1, h2⟩ := ihT ((Finset.subset_insert O S).trans hsub) hS
                  exact ⟨T', hT'S.trans (Finset.subset_insert O S), h1, h2⟩
                · refine ⟨insert O S, Finset.Subset.rfl, hge, ?_⟩
                  have hO_mem : O ∈ orbs := hsub (Finset.mem_insert_self O S)
                  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hO_mem
                  have hO_lt : (orbOf x).card < r := hall x
                  have hunion : ((insert (orbOf x) S).biUnion id).card ≤
                      (orbOf x).card + (S.biUnion id).card := by
                    rw [Finset.biUnion_insert, id_eq]; exact Finset.card_union_le _ _
                  omega
            obtain ⟨T', hT'sub, h1, h2⟩ := hstep orbs Finset.Subset.rfl (by
              rw [hcov_univ, Finset.card_univ, hcard]; omega)
            have hT'inv : ∀ g ∈ K, ∀ y ∈ T'.biUnion id, (g : Perm α) y ∈ T'.biUnion id := by
              intro g hg y hy
              obtain ⟨O, hOT', hyO⟩ := Finset.mem_biUnion.mp hy
              obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (hT'sub hOT')
              exact Finset.mem_biUnion.mpr ⟨orbOf x, hOT', horb_inv x g hg y hyO⟩
            rcases hinv_avoid (T'.biUnion id) hT'inv with hlt | hgt <;> omega
          obtain ⟨x₀, hx₀_big⟩ := hex_big
          let O : Finset α := orbOf x₀
          have hO_gt : n - r < O.card :=
            (hinv_avoid O (horb_inv x₀)).resolve_left (not_lt.mpr hx₀_big)
          have hO_ne_univ : O ≠ Finset.univ := by
            intro hEq; apply htrans
            refine ⟨fun x y => ?_⟩
            have hx : x ∈ O := hEq ▸ Finset.mem_univ x
            have hy : y ∈ O := hEq ▸ Finset.mem_univ y
            obtain ⟨g₁, hg₁, rfl⟩ := (Finset.mem_filter.mp hx).2
            obtain ⟨g₂, hg₂, rfl⟩ := (Finset.mem_filter.mp hy).2
            refine ⟨⟨(g₂ * g₁⁻¹ : alternatingGroup α).1, ⟨g₂ * g₁⁻¹, K.mul_mem hg₂ (K.inv_mem hg₁),
              rfl⟩⟩, ?_⟩
            change (g₂ : Perm α) ((g₁ : Perm α)⁻¹ ((g₁ : Perm α) x₀)) = (g₂ : Perm α) x₀
            simp
          let Δ : Finset α := Oᶜ
          set d := Δ.card
          have hOd : O.card + d = n := by rw [← hcard]; exact Finset.card_add_card_compl O
          have hd1 : 1 ≤ d := by
            by_contra hd0
            have hDe : Δ = ∅ := Finset.card_eq_zero.mp (by omega)
            exact hO_ne_univ (by rw [← compl_compl O, show Oᶜ =
              Δ from rfl, hDe, Finset.compl_empty])
          have hdr : d < r := by omega
          have hK_setwise : K ≤ setwiseStabAlt Δ := by
            intro g hg x hx
            rw [Finset.mem_compl] at hx ⊢
            intro hgx
            have hinv := horb_inv x₀ g⁻¹ (K.inv_mem hg) ((g : Perm α) x) hgx
            exact hx (by simpa using hinv)
          let φ : alternatingGroup O →* alternatingGroup α := alternatingGroup.ofSubtype O
          have hφ_range : φ.range = pointwiseStabAlt Δ := by
            ext g
            simp only [MonoidHom.mem_range, mem_pointwiseStabAlt_iff]
            constructor
            · rintro ⟨a, rfl⟩ x hx
              simp only [φ, alternatingGroup.coe_ofSubtype]
              exact Perm.ofSubtype_apply_of_not_mem a.1 (Finset.mem_compl.mp hx)
            · intro hfix
              have hpres : ∀ x : α, (g : Perm α) x ∈ O ↔ x ∈ O := fun x => by
                constructor
                · intro hgx; by_contra hx
                  have := hfix x (Finset.mem_compl.mpr hx); exact hx (this ▸ hgx)
                · intro hx; by_contra hgx
                  have hne : (g : Perm α) x ≠ x := fun e => hgx (e.symm ▸ hx)
                  have h1 := hfix ((g : Perm α) x) (Finset.mem_compl.mpr hgx)
                  exact hne ((g : Perm α).injective h1)
              let p : Perm O := Perm.subtypePerm g.1 hpres
              have hp_alt : p ∈ alternatingGroup O := by
                have hg_eq : g.1 = Perm.ofSubtype p := by
                  ext x; by_cases hx : x ∈ O
                  · simp [p, Perm.ofSubtype_apply_of_mem _ hx, Perm.subtypePerm_apply]
                  · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
                    exact hfix x (Finset.mem_compl.mpr hx)
                rw [Perm.mem_alternatingGroup, ← Perm.sign_ofSubtype, ← hg_eq]
                exact Perm.mem_alternatingGroup.mp g.2
              refine ⟨⟨p, hp_alt⟩, Subtype.ext ?_⟩
              ext x; simp only [φ, alternatingGroup.coe_ofSubtype]
              by_cases hx : x ∈ O
              · simp [p, Perm.ofSubtype_apply_of_mem _ hx, Perm.subtypePerm_apply]
              · rw [Perm.ofSubtype_apply_of_not_mem _ hx]
                exact (hfix x (Finset.mem_compl.mpr hx)).symm
          let L : Subgroup (alternatingGroup O) := K.comap φ
          have hL_idx_mul : L.index * n.choose d ≤ K.index := by
            have hφ_mem : ∀ x, φ x ∈ pointwiseStabAlt Δ := fun x => hφ_range ▸ ⟨x, rfl⟩
            have hL_rel : L.index = (K ⊓ pointwiseStabAlt Δ).relIndex (pointwiseStabAlt Δ) := by
              let fL : (alternatingGroup O ⧸ L) →
                  (pointwiseStabAlt Δ ⧸ (K ⊓ pointwiseStabAlt Δ).subgroupOf (pointwiseStabAlt Δ)) :=
                fun q => Quotient.liftOn' q
                  (fun a => QuotientGroup.mk (⟨φ a, hφ_mem a⟩ : pointwiseStabAlt Δ))
                  (fun a b hab => by
                    rw [QuotientGroup.leftRel_apply] at hab
                    apply QuotientGroup.eq.mpr
                    change (⟨φ a, _⟩⁻¹ * ⟨φ b, _⟩ : pointwiseStabAlt Δ).1 ∈ K ⊓ pointwiseStabAlt Δ
                    have hmem : (φ a)⁻¹ * φ b ∈ K := by
                      rw [← map_inv, ← map_mul]; exact hab
                    exact ⟨hmem, (pointwiseStabAlt Δ).mul_mem
                      ((pointwiseStabAlt Δ).inv_mem (hφ_mem a)) (hφ_mem b)⟩)
              let e : (alternatingGroup O ⧸ L) ≃
                  (pointwiseStabAlt Δ ⧸ (K ⊓ pointwiseStabAlt Δ).subgroupOf (pointwiseStabAlt Δ)) :=
                Equiv.ofBijective fL
                  ⟨fun q₁ q₂ h => Quotient.inductionOn₂' q₁ q₂ (fun a b hab => by
                      have hmem := QuotientGroup.eq.mp hab
                      exact QuotientGroup.eq.mpr (by
                        change φ (a⁻¹ * b) ∈ K; rw [map_mul, map_inv]; exact hmem.1)) h,
                   fun q => Quotient.inductionOn' q fun ⟨g, hg⟩ => by
                    obtain ⟨a, ha⟩ := hφ_range ▸ hg
                    refine ⟨QuotientGroup.mk a, ?_⟩
                    change QuotientGroup.mk (⟨φ a, _⟩ : pointwiseStabAlt Δ) =
                      QuotientGroup.mk (⟨g, hg⟩ : pointwiseStabAlt Δ)
                    congr 1; exact Subtype.ext ha⟩
              exact Nat.card_congr e
            have hrel_le : (K ⊓ pointwiseStabAlt Δ).relIndex (pointwiseStabAlt Δ) ≤
                K.relIndex (setwiseStabAlt Δ) := by
              let f : (pointwiseStabAlt Δ ⧸
                    (K ⊓ pointwiseStabAlt Δ).subgroupOf (pointwiseStabAlt Δ)) →
                  (setwiseStabAlt Δ ⧸ K.subgroupOf (setwiseStabAlt Δ)) :=
                fun q => Quotient.liftOn' q
                  (fun a => QuotientGroup.mk
                    (⟨a.1, pointwiseStabAlt_le_setwiseStabAlt Δ a.2⟩ : setwiseStabAlt Δ))
                  (fun a b hab => by
                    rw [QuotientGroup.leftRel_apply] at hab
                    exact QuotientGroup.eq.mpr hab.1)
              have hfinj : Function.Injective f := fun q₁ q₂ h =>
                Quotient.inductionOn₂' q₁ q₂ (fun a b hab => by
                  have hmem := QuotientGroup.eq.mp hab
                  exact QuotientGroup.eq.mpr ⟨hmem, (pointwiseStabAlt Δ).mul_mem
                    ((pointwiseStabAlt Δ).inv_mem a.2) b.2⟩) h
              exact Nat.card_le_card_of_injective f hfinj
            have hmul_idx := Subgroup.relIndex_mul_index hK_setwise
            have hstab_idx : (setwiseStabAlt Δ).index = n.choose d := by
              rw [← hcard]
              exact index_setwiseStabAlt_of_pos_of_lt (by omega) hd1 (by omega)
            rw [hstab_idx] at hmul_idx
            rw [hL_rel, ← hmul_idx]
            exact Nat.mul_le_mul_right _ hrel_le
          have hL_idx_lt : L.index < O.card.choose (r - d) := by
            have hch_mul := Nat.choose_mul (n := n) (k := r) (s := d) (by omega)
            have hch_rd : 1 ≤ r.choose d := Nat.choose_pos (by omega)
            have h1 : n.choose r ≤ n.choose d * O.card.choose (r - d) := by
              calc
                n.choose r = n.choose r * 1 := (mul_one _).symm
                _ ≤ n.choose r * r.choose d := Nat.mul_le_mul_left _ hch_rd
                _ = n.choose d * (n - d).choose (r - d) := hch_mul
                _ = n.choose d * O.card.choose (r - d) := by rw [show n - d = O.card by omega]
            have h2 : L.index * n.choose d < O.card.choose (r - d) * n.choose d := by
              calc
                L.index * n.choose d ≤ K.index := hL_idx_mul
                _ < n.choose r := hidx
                _ ≤ n.choose d * O.card.choose (r - d) := h1
                _ = O.card.choose (r - d) * n.choose d := mul_comm _ _
            exact Nat.lt_of_mul_lt_mul_right h2
          have hIH_res : ∃ Δ' : Finset O, Δ'.card < r - d ∧
              pointwiseStabAlt Δ' ≤ L ∧ L ≤ setwiseStabAlt Δ' := by
            by_cases hrd1 : r - d = 1
            · rw [hrd1] at hL_idx_lt ⊢
              exact jordanLiebeck_base_r_eq_one (by rw [Fintype.card_coe]; omega)
                (by simpa [Fintype.card_coe] using hL_idx_lt)
            · exact ih O.card (by omega) (by omega) (Fintype.card_coe O)
                (r := r - d) (by omega) (by omega) hL_idx_lt
          obtain ⟨Δ', hΔ'_card, hpt_L, hL_set⟩ := hIH_res
          have hΔ'_empty : Δ' = ∅ := by
            by_contra hne_emp
            have hΔ'_pos : 1 ≤ Δ'.card :=
              Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne_emp)
            let T : Finset α := (Δ'ᶜ : Finset O).map ⟨Subtype.val, Subtype.val_injective⟩
            have hT_sub : T ⊆ O := by
              intro x hx; obtain ⟨⟨y, hy⟩, -, rfl⟩ := Finset.mem_map.mp hx; exact hy
            have hT_card : T.card = O.card - Δ'.card := by
              rw [Finset.card_map]
              have := Finset.card_add_card_compl Δ'
              rw [Fintype.card_coe] at this; omega
            have hT_gt_half : O.card < 2 * T.card := by omega
            have hT_lt_O : T.card < O.card := by omega
            have hT_ge3 : 3 ≤ T.card := by omega
            have hT_inv_K : ∀ g ∈ K, ∀ x ∈ T, (g : Perm α) x ∈ T := by
              intro g hg
              have hT_trans : ∀ x ∈ T, ∀ y ∈ T,
                  ∃ h ∈ K ⊓ pointwiseStabAlt Δ, (h : Perm α) x = y := by
                intro x hx y hy
                by_cases hxy : x = y
                · exact ⟨1, Subgroup.one_mem _, hxy⟩
                · obtain ⟨z, hz⟩ := Finset.nonempty_of_ne_empty (show (T.erase x).erase y ≠ ∅ by
                    intro he
                    have h1 := Finset.card_erase_of_mem hx
                    have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩)
                    rw [he, Finset.card_empty] at h2; omega)
                  have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
                  have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                  have hzT : z ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
                  let x' : O := ⟨x, hT_sub hx⟩
                  let y' : O := ⟨y, hT_sub hy⟩
                  let z' : O := ⟨z, hT_sub hzT⟩
                  have hx'y' : x' ≠ y' := fun e => hxy (congrArg Subtype.val e)
                  have hx'z' : x' ≠ z' := fun e => hzx (congrArg Subtype.val e).symm
                  have hy'z' : y' ≠ z' := fun e => hzy (congrArg Subtype.val e).symm
                  let cO : alternatingGroup O :=
                    ⟨swap x' z' * swap x' y', swap_mul_swap_mem_alt hx'z' hx'y'⟩
                  have hcO_pt : cO ∈ pointwiseStabAlt Δ' := by
                    rw [mem_pointwiseStabAlt_iff]
                    intro u hu
                    have hu_not : ∀ w ∈ T, u.1 ≠ w := fun w hw e => by
                      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
                      exact (Finset.mem_compl.mp hv) (Subtype.ext e ▸ hu)
                    have hux : u ≠ x' := fun e => hu_not x hx (congrArg Subtype.val e)
                    have huy : u ≠ y' := fun e => hu_not y hy (congrArg Subtype.val e)
                    have huz : u ≠ z' := fun e => hu_not z hzT (congrArg Subtype.val e)
                    simp [cO, Perm.mul_apply, swap_apply_of_ne_of_ne hux huy,
                      swap_apply_of_ne_of_ne hux huz]
                  refine ⟨φ cO, ⟨hpt_L hcO_pt, hφ_range ▸ ⟨cO, rfl⟩⟩, ?_⟩
                  change Perm.ofSubtype cO.1 x = y
                  rw [Perm.ofSubtype_apply_of_mem _ (hT_sub hx)]
                  change (cO.1 x' : α) = y
                  simp [cO, Perm.mul_apply, swap_apply_left,
                    swap_apply_of_ne_of_ne hx'y'.symm hy'z', y']
              have hT_stab : ∀ h ∈ K ⊓ pointwiseStabAlt Δ, ∀ u ∈ T, (h : Perm α) u ∈ T := by
                intro h ⟨hhK, hhpt⟩ u hu
                obtain ⟨a, rfl⟩ := hφ_range ▸ hhpt
                have ha_set : a ∈ setwiseStabAlt Δ' := hL_set hhK
                obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hu
                refine Finset.mem_map.mpr ⟨a.1 v, ?_, ?_⟩
                · rw [Finset.mem_compl] at hv ⊢
                  intro hmem
                  have h1 : a⁻¹ ∈ setwiseStabAlt Δ' := (setwiseStabAlt Δ').inv_mem ha_set
                  exact hv (by simpa using h1 (a.1 v) hmem)
                · change (a.1 v).1 = Perm.ofSubtype a.1 v.1
                  rw [Perm.ofSubtype_apply_of_mem _ v.2]
              have hgT_sub : T.image (g : Perm α) ⊆ O := by
                intro u hu; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
                exact horb_inv x₀ g hg v (hT_sub hv)
              have hinter_ne : (T.image (g : Perm α) ∩ T).Nonempty := by
                by_contra hemp
                have hdisj := Finset.disjoint_iff_inter_eq_empty.mpr
                  (Finset.not_nonempty_iff_eq_empty.mp hemp)
                have hle := Finset.card_le_card (Finset.union_subset hgT_sub hT_sub)
                rw [Finset.card_union_of_disjoint hdisj,
                  Finset.card_image_of_injective _ (g : Perm α).injective] at hle
                omega
              obtain ⟨w, hw⟩ := hinter_ne
              obtain ⟨x₁, hx₁T, hgx₁⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hw).1
              have hwT : w ∈ T := (Finset.mem_inter.mp hw).2
              intro x hxT
              obtain ⟨h, hh, hhx⟩ := hT_trans x₁ hx₁T x hxT
              have hconj : g * h * g⁻¹ ∈ K ⊓ pointwiseStabAlt Δ := by
                refine ⟨K.mul_mem (K.mul_mem hg hh.1) (K.inv_mem hg), ?_⟩
                change g * h * g⁻¹ ∈ pointwiseStabAlt Δ
                rw [mem_pointwiseStabAlt_iff]
                intro u hu
                have hginv_u : (g : Perm α)⁻¹ u ∈ Δ :=
                  (setwiseStabAlt Δ).inv_mem (hK_setwise hg) u hu
                have hfix := mem_pointwiseStabAlt_iff.mp hh.2 ((g : Perm α)⁻¹ u) hginv_u
                change (g : Perm α) ((h : Perm α) ((g : Perm α)⁻¹ u)) = u
                rw [hfix]; simp
              have hres := hT_stab (g * h * g⁻¹) hconj w hwT
              have heval : ((g * h * g⁻¹ : alternatingGroup α) : Perm α) w = (g : Perm α) x := by
                simp [← hgx₁, hhx]
              exact heval ▸ hres
            obtain ⟨t₀, ht₀⟩ := Finset.nonempty_of_ne_empty (show T ≠ ∅ by
              intro h; rw [h, Finset.card_empty] at hT_ge3; omega)
            obtain ⟨u₀, hu₀O, hu₀T⟩ : ∃ u₀ ∈ O, u₀ ∉ T := by
              by_contra hall; push Not at hall
              have := Finset.card_le_card hall; omega
            obtain ⟨g₁, hg₁, hg₁x⟩ := (Finset.mem_filter.mp (hT_sub ht₀)).2
            obtain ⟨g₂, hg₂, hg₂x⟩ := (Finset.mem_filter.mp hu₀O).2
            have hmem := hT_inv_K (g₂ * g₁⁻¹) (K.mul_mem hg₂ (K.inv_mem hg₁)) t₀ ht₀
            have heval : ((g₂ * g₁⁻¹ : alternatingGroup α) : Perm α) t₀ = u₀ := by
              simp [← hg₁x, hg₂x]
            exact hu₀T (heval ▸ hmem)
          subst hΔ'_empty
          refine ⟨Δ, hdr, ?_, hK_setwise⟩
          intro g hg
          obtain ⟨a, rfl⟩ := hφ_range ▸ hg
          exact hpt_L (by rw [pointwiseStabAlt_empty]; trivial)

/-- **Jordan–Liebeck Theorem** (J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts
in Mathematics 163, Springer, 1996, Theorem 5.2A; originally M. W. Liebeck, *Arch. Math.*
43(1):11–15, 1984):
Let `n = |α| ≥ 10` and `1 ≤ r` with `3 r < n`. If `K ≤ A_n` has index `[A_n : K] < choose n r`,
then there exists a subset `Δ ⊆ α` with `|Δ| < r` such that `(A_n)_{(Δ)} ≤ K ≤ (A_n)_{Δ}`. -/
theorem jordanLiebeck_alternating_large_subgroup
    {α : Type*} [Fintype α] [DecidableEq α]
    (h10 : 10 ≤ Fintype.card α) {r : ℕ} (hr1 : 1 ≤ r) (hr3 : 3 * r < Fintype.card α)
    {K : Subgroup (alternatingGroup α)} (hidx : K.index < (Fintype.card α).choose r) :
    ∃ Δ : Finset α, Δ.card < r ∧ pointwiseStabAlt Δ ≤ K ∧ K ≤ setwiseStabAlt Δ :=
  jordanLiebeck_alternating_large_subgroup_nine (Fintype.card α) (by omega) rfl hr1 hr3 hidx

/-! ### Sharpness Witness -/

/-- Sharpness witness (`r = 2`): the setwise pair stabilizer `(A_n)_{{a, b}}` has index
exactly `choose n 2` and does NOT satisfy the conclusion for any `Δ` with `|Δ| < 2`. -/
theorem not_jordanLiebeck_at_choose_two {α : Type*} [Fintype α] [DecidableEq α]
    (h5 : 5 ≤ Fintype.card α) {a b : α} (hab : a ≠ b) :
    (setwiseStabAlt ({a, b} : Finset α)).index = (Fintype.card α).choose 2 ∧
      ¬ ∃ Δ : Finset α, Δ.card < 2 ∧
        pointwiseStabAlt Δ ≤ setwiseStabAlt ({a, b} : Finset α) ∧
        setwiseStabAlt ({a, b} : Finset α) ≤ setwiseStabAlt Δ := by
  have hΔ2 : ({a, b} : Finset α).card = 2 := Finset.card_pair hab
  have hcompl2 : 2 ≤ (({a, b} : Finset α)ᶜ : Finset α).card := by
    have := Finset.card_add_card_compl ({a, b} : Finset α); omega
  refine ⟨by rw [index_setwiseStabAlt _ (by omega) hcompl2, hΔ2], ?_⟩
  rintro ⟨Δ, hΔlt, hle1, hle2⟩
  have hΔ_cases : Δ.card = 1 ∨ Δ.card = 0 := by omega
  rcases hΔ_cases with h1 | h0
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    by_cases hxab : x = a ∨ x = b
    · obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 <
        (({a, b} : Finset α)ᶜ : Finset α).card)
      have hca : c ≠ a := fun h => (Finset.mem_compl.mp hc)
        (by rw [h]; exact Finset.mem_insert_self a _)
      have hcb : c ≠ b := fun h => (Finset.mem_compl.mp hc)
        (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hda : d ≠ a := fun h => (Finset.mem_compl.mp hd)
        (by rw [h]; exact Finset.mem_insert_self a _)
      have hdb : d ≠ b := fun h => (Finset.mem_compl.mp hd)
        (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      let g : alternatingGroup α := ⟨swap a b * swap c d, swap_mul_swap_mem_alt hab hcd⟩
      have hg : g ∈ setwiseStabAlt ({a, b} : Finset α) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp [g, Perm.mul_apply, swap_apply_of_ne_of_ne hca.symm hda.symm, swap_apply_left]
        · rw [Finset.mem_singleton.mp hw']
          simp [g, Perm.mul_apply, swap_apply_of_ne_of_ne hcb.symm hdb.symm, swap_apply_right]
      have hfix : (g : Perm α) x = x :=
        Finset.mem_singleton.mp (hle2 hg x (Finset.mem_singleton_self x))
      rcases hxab with rfl | rfl
      · exact (by simp [g, Perm.mul_apply, swap_apply_of_ne_of_ne hca.symm hda.symm,
          swap_apply_left, hab.symm] : (g : Perm α) x ≠ x) hfix
      · exact (by simp [g, Perm.mul_apply, swap_apply_of_ne_of_ne hcb.symm hdb.symm,
          swap_apply_right, hab] : (g : Perm α) x ≠ x) hfix
    · push Not at hxab
      obtain ⟨hxa, hxb⟩ := hxab
      have hcard_c : 2 ≤ ((({a, b} : Finset α)ᶜ).erase x).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr (by simp [hxa, hxb]))]
        have := Finset.card_add_card_compl ({a, b} : Finset α)
        omega
      obtain ⟨c, hc, d, hd, hcd⟩ := Finset.one_lt_card.mp (by omega : 1 <
        ((({a, b} : Finset α)ᶜ).erase x).card)
      have hcx : c ≠ x := (Finset.mem_erase.mp hc).1
      have hdx : d ≠ x := (Finset.mem_erase.mp hd).1
      have hca : c ≠ a := fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp hc).2)
        (by rw [h]; exact Finset.mem_insert_self a _)
      have hcb : c ≠ b := fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp hc).2)
        (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have hda : d ≠ a := fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp hd).2)
        (by rw [h]; exact Finset.mem_insert_self a _)
      have hdb : d ≠ b := fun h => (Finset.mem_compl.mp (Finset.mem_erase.mp hd).2)
        (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      let g : alternatingGroup α :=
        ⟨swap x d * swap x c, swap_mul_swap_mem_alt hdx.symm hcx.symm⟩
      have hg : g ∈ setwiseStabAlt ({a, b} : Finset α) := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp [g, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hxa) hca.symm,
            swap_apply_of_ne_of_ne (Ne.symm hxa) hda.symm]
        · rw [Finset.mem_singleton.mp hw']
          simp [g, Perm.mul_apply, swap_apply_of_ne_of_ne (Ne.symm hxb) hcb.symm,
            swap_apply_of_ne_of_ne (Ne.symm hxb) hdb.symm]
      have hfix : (g : Perm α) x = x :=
        Finset.mem_singleton.mp (hle2 hg x (Finset.mem_singleton_self x))
      exact (by simp [g, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hcx hcd,
        hcx] : (g : Perm α) x ≠ x) hfix
  · have hΔ0 : Δ = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hΔ0
    have htop : setwiseStabAlt ({a, b} : Finset α) = ⊤ := by
      rw [eq_top_iff]; intro g _; exact hle1 (by simp)
    have hidx := index_setwiseStabAlt ({a, b} : Finset α) (by omega) hcompl2
    rw [htop, Subgroup.index_top, hΔ2] at hidx
    have hch : 10 ≤ (Fintype.card α).choose 2 := by
      calc 10 = Nat.choose 5 2 := by decide
      _ ≤ (Fintype.card α).choose 2 := Nat.choose_le_choose 2 h5
    omega

end PaperLib.GroupTheory
