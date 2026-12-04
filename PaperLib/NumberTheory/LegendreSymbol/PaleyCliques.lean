module

public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import PaperLib.NumberTheory.LegendreSymbol.PaleySrg
public import PaperLib.NumberTheory.LegendreSymbol.PaleyTwoSquares
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.SrgFourVertex
import PaperLib.NumberTheory.LegendreSymbol.CubicCharacterSum
import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.JacobiSum

/-!
# Four-Clique Counts of Paley Graphs (Evans–Pulham–Sheehan Theorem)

This module establishes the Evans–Pulham–Sheehan (1981) exact `4`-clique count for Paley graphs
over finite fields `F` with `|F| ≡ 1 (mod 4)`:

1. **Reduction to ordered adjacent pairs in `N(0) ∩ N(1)`**:
   `FiniteField.twentyFour_mul_card_cliqueFinset_four_paleyGraph` and
   `FiniteField.fortyEight_mul_card_cliqueFinset_four_paleyGraph`.
2. **Evans–Pulham–Sheehan `4`-clique formula**: character-weight expansion, bijection
   `{t : Fˣ // (t + t⁻¹)² = 4u} ≃ √u × √(u - 1)`, quartic Jacobi-sum evaluation in
   `𝓞 (CyclotomicField 4 ℚ)`, and general / prime / `ZMod p` `4`-clique formulas.
3. **Concrete `[Nontrivial]` and sharpness witnesses**: evaluations at `ZMod 5`, `ZMod 13`,
   `ZMod 17`, exact `75`-clique count at `|F| = 25`, and a `GaloisField 5 2` sharpness witness
   showing `Nat.Prime (Fintype.card F)` cannot be dropped from
   `FiniteField.card_cliqueFinset_four_paleyGraph_of_prime`.

## Main declarations

- `FiniteField.twentyFour_mul_card_cliqueFinset_four_paleyGraph`,
  `FiniteField.fortyEight_mul_card_cliqueFinset_four_paleyGraph`,
  `FiniteField.card_cliqueFinset_four_paleyGraph_exists`,
  `FiniteField.card_cliqueFinset_four_paleyGraph_of_prime`,
  `FiniteField.card_cliqueFinset_four_paleyGraph_zmod`,
  `FiniteField.card_cliqueFinset_four_paleyGraph_zmod_of_sq_add_sq`.
- `FiniteField.card_cliqueFinset_four_paleyGraph_zmod_five`,
  `FiniteField.card_cliqueFinset_four_paleyGraph_zmod_thirteen`,
  `FiniteField.card_cliqueFinset_four_paleyGraph_zmod_seventeen`,
  `FiniteField.card_cliqueFinset_four_paleyGraph_of_card_eq_twentyFive`,
  `FiniteField.not_card_cliqueFinset_four_paleyGraph_formula_at_twentyFive`,
  `FiniteField.exists_field_card_twentyFive_sharpness`.
-/

@[expose] public section

open scoped Finset

namespace FiniteField

section EvansPulhamSheehan

section NoDecEq

variable {F : Type*} [Field F] [Fintype F]

private lemma quadraticChar_neg_one_eq_one [DecidableEq F] (hF : Fintype.card F % 4 = 1) :
    quadraticChar F (-1) = 1 :=
  quadraticChar_neg_one_of_card_mod_four_eq_one hF

private lemma paleyGraph_adj_zero_one (hF : Fintype.card F % 4 = 1) :
    (paleyGraph F hF).Adj 0 1 := by
  rw [paleyGraph_adj_iff]
  exact ⟨zero_ne_one, by rw [zero_sub]; exact isSquare_neg_one_iff.mpr (by omega)⟩

private def paleyAffineIso (hF : Fintype.card F % 4 = 1) {a b : F}
    (hab : (paleyGraph F hF).Adj a b) : paleyGraph F hF ≃g paleyGraph F hF where
  toFun z := (z - a) / (b - a)
  invFun w := a + w * (b - a)
  left_inv z := by have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne.symm; field_simp [hba]; ring
  right_inv w := by have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne.symm; field_simp [hba]; ring
  map_rel_iff' {z₁ z₂} := by
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne.symm
    have hsq_ba : IsSquare (b - a) := by
      have hneg : IsSquare (-1 : F) := isSquare_neg_one_iff.mpr (by omega)
      simpa only [neg_one_mul, neg_sub] using hneg.mul ((paleyGraph_adj_iff hF).mp hab).2
    change (paleyGraph F hF).Adj ((z₁ - a) / (b - a)) ((z₂ - a) / (b - a)) ↔
      (paleyGraph F hF).Adj z₁ z₂
    rw [paleyGraph_adj_iff, paleyGraph_adj_iff, ne_eq, ne_eq,
      show (z₁ - a) / (b - a) - (z₂ - a) / (b - a) = (z₁ - z₂) / (b - a) by ring,
      show ((z₁ - a) / (b - a) = (z₂ - a) / (b - a)) ↔ z₁ = z₂ from by
        refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
        have hsub : (z₁ - a) / (b - a) - (z₂ - a) / (b - a) = 0 := sub_eq_zero.mpr h
        rw [show (z₁ - a) / (b - a) - (z₂ - a) / (b - a) = (z₁ - z₂) / (b - a) by ring] at hsub
        exact sub_eq_zero.mp ((div_eq_zero_iff.mp hsub).resolve_right hba)]
    refine and_congr_right fun _ ↦ ?_
    obtain ⟨r, hr⟩ := hsq_ba; have hr0 : r ≠ 0 := fun h0 ↦ hba (by rw [hr, h0, mul_zero])
    rw [hr]; constructor
    · rintro ⟨s, hs⟩; refine ⟨s * r, ?_⟩
      have hmul : (z₁ - z₂) / (r * r) * (r * r) = s * s * (r * r) := by rw [hs]
      rw [div_mul_cancel₀ _ (mul_ne_zero hr0 hr0)] at hmul; linear_combination hmul
    · rintro ⟨s, hs⟩; exact ⟨s / r, by rw [hs]; field_simp [hr0]⟩

private lemma paleyAffineIso_apply_left (hF : Fintype.card F % 4 = 1) {a b : F}
    (hab : (paleyGraph F hF).Adj a b) : paleyAffineIso hF hab a = 0 := by
  change (a - a) / (b - a) = 0; rw [sub_self, zero_div]

private lemma paleyAffineIso_apply_right (hF : Fintype.card F % 4 = 1) {a b : F}
    (hab : (paleyGraph F hF).Adj a b) : paleyAffineIso hF hab b = 1 := by
  change (b - a) / (b - a) = 1; exact div_self (sub_ne_zero.mpr hab.ne.symm)

end NoDecEq

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma sum_units_add_zero {M : Type*} [AddCommMonoid M] (f : F → M) :
    f 0 + ∑ x : Fˣ, f x = ∑ x : F, f x := by
  have hsum : ∑ x : F, f x = f 0 + ∑ x ∈ Finset.univ.erase (0 : F), f x :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))).symm
  let heqv : Fˣ ≃ {x : F // x ∈ Finset.univ.erase (0 : F)} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.ne_zero, Finset.mem_univ _⟩⟩
      invFun := fun x ↦ Units.mk0 x.1 (Finset.mem_erase.mp x.2).1
      left_inv := fun x ↦ Units.ext rfl, right_inv := fun _ ↦ rfl }
  have hsub : ∑ x : Fˣ, f x = ∑ x ∈ Finset.univ.erase (0 : F), f x := by
    rw [← Finset.sum_coe_sort (Finset.univ.erase (0 : F)) f]
    exact Fintype.sum_bijective heqv heqv.bijective (fun x : Fˣ ↦ f x)
      (fun y : {x : F // x ∈ Finset.univ.erase (0 : F)} ↦ f y.1) fun _ ↦ rfl
  rw [hsum, hsub]

/-- Reduction of `4`-cliques to `2`-cliques in the common neighborhood of `0` and `1`:
`24 * #(G.cliqueFinset 4) = |F| * (|F| - 1) * #{p ∈ G.cliqueFinset 2 | p ⊆ S}`, where
`S = (G.commonNeighbors 0 1).toFinset`. -/
theorem twentyFour_mul_card_cliqueFinset_four_paleyGraph (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] :
    24 * #((paleyGraph F hF).cliqueFinset 4) =
      Fintype.card F * (Fintype.card F - 1) *
        #(((paleyGraph F hF).cliqueFinset 2).filter
          fun p ↦ p ⊆ ((paleyGraph F hF).commonNeighbors 0 1).toFinset) := by
  let S := ((paleyGraph F hF).commonNeighbors 0 1).toFinset
  let P₂ := ((paleyGraph F hF).cliqueFinset 2).filter fun p ↦ p ⊆ S
  let Eord := (Finset.univ ×ˢ Finset.univ).filter fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2
  let SL := ((paleyGraph F hF).cliqueFinset 4).sigma fun c ↦ c.offDiag
  have hcardL : #SL = 12 * #((paleyGraph F hF).cliqueFinset 4) := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun c hc ↦ by
      rw [Finset.offDiag_card, (SimpleGraph.mem_cliqueFinset_iff.mp hc).card_eq],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hcardR : #(Eord ×ˢ P₂) = 2 * #(paleyGraph F hF).edgeFinset * #P₂ := by
    rw [Finset.card_product, (paleyGraph F hF).two_mul_card_edgeFinset]; rfl
  have hbij : #SL = #(Eord ×ˢ P₂) := by
    refine Finset.card_bij'
      (fun x hx ↦
        have hmem := Finset.mem_sigma.mp hx
        have h4 := (SimpleGraph.mem_cliqueFinset_iff.mp hmem.1).isClique
        have hoff := Finset.mem_offDiag.mp hmem.2
        (x.2, ((x.1.erase x.2.1).erase x.2.2).image
          (paleyAffineIso hF (h4 hoff.1 hoff.2.1 hoff.2.2))))
      (fun y hy ↦
        have hmem := Finset.mem_product.mp hy
        have hadj := (Finset.mem_filter.mp hmem.1).2
        ⟨insert y.1.1 (insert y.1.2 (y.2.image (paleyAffineIso hF hadj).symm)), y.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨c, a, b⟩ hx
      obtain ⟨hc, hab⟩ := Finset.mem_sigma.mp hx
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      have h4 := SimpleGraph.mem_cliqueFinset_iff.mp hc; let φ := paleyAffineIso hF (h4.1 ha hb hne)
      have hc' : (paleyGraph F hF).IsNClique 2 ((c.erase a).erase b) := by
        simpa [h4.card_eq] using (h4.erase_of_mem ha).erase_of_mem
          (Finset.mem_erase.mpr ⟨hne.symm, hb⟩)
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _⟩, h4.1 ha hb hne⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
      · rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff,
          Finset.card_image_of_injective _ φ.injective, hc'.2]
        refine ⟨fun _ hx₁ _ hy₁ hxy ↦ ?_, rfl⟩
        obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy₁
        exact φ.map_rel_iff.mpr (hc'.1 hx' hy' fun h ↦ hxy (congrArg φ h))
      · intro z hz; obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hz
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx').2).1
        have hxb : x ≠ b := (Finset.mem_erase.mp hx').1
        have hxc : x ∈ c := Finset.erase_subset _ _ (Finset.erase_subset _ _ hx')
        rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors,
          ← paleyAffineIso_apply_left hF (h4.1 ha hb hne),
          ← paleyAffineIso_apply_right hF (h4.1 ha hb hne), φ.map_rel_iff, φ.map_rel_iff]
        exact ⟨h4.1 ha hxc hxa.symm, h4.1 hb hxc hxb.symm⟩
    · rintro ⟨⟨a, b⟩, q⟩ hy
      obtain ⟨hab_mem, hq⟩ := Finset.mem_product.mp hy
      have hab : (paleyGraph F hF).Adj a b := (Finset.mem_filter.mp hab_mem).2
      have hqmem := Finset.mem_filter.mp hq
      have hq2 := SimpleGraph.mem_cliqueFinset_iff.mp hqmem.1
      let φ := paleyAffineIso hF hab; let q' := q.image φ.symm
      have hq'_n : (paleyGraph F hF).IsNClique 2 q' := by
        rw [SimpleGraph.isNClique_iff, Finset.card_image_of_injective _ φ.symm.injective, hq2.2]
        refine ⟨fun _ hx₁ _ hy₁ hxy ↦ ?_, rfl⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx₁
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy₁
        exact φ.symm.map_rel_iff.mpr (hq2.1 hu hv fun h ↦ hxy (congrArg φ.symm h))
      have hb_adj : ∀ z ∈ q', (paleyGraph F hF).Adj b z := fun _ hz ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
        have hcomm := (SimpleGraph.mem_commonNeighbors _).mp (Set.mem_toFinset.mp (hqmem.2 hu))
        have h1u : (paleyGraph F hF).Adj (φ b) u := by
          simpa [φ, paleyAffineIso_apply_right hF hab] using hcomm.2
        simpa [φ.symm_apply_apply] using φ.symm.map_rel_iff.mpr h1u
      have ha_adj : ∀ z ∈ insert b q', (paleyGraph F hF).Adj a z := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hab
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
          have hcomm := (SimpleGraph.mem_commonNeighbors _).mp (Set.mem_toFinset.mp (hqmem.2 hu))
          have h0u : (paleyGraph F hF).Adj (φ a) u := by
            simpa [φ, paleyAffineIso_apply_left hF hab] using hcomm.1
          simpa [φ.symm_apply_apply] using φ.symm.map_rel_iff.mpr h0u
      refine Finset.mem_sigma.mpr
        ⟨SimpleGraph.mem_cliqueFinset_iff.mpr ((hq'_n.insert hb_adj).insert ha_adj),
        Finset.mem_offDiag.mpr ⟨Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hab.ne⟩⟩
    · rintro ⟨c, a, b⟩ hx
      obtain ⟨hc, hab⟩ := Finset.mem_sigma.mp hx
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      have h4 := (SimpleGraph.mem_cliqueFinset_iff.mp hc).isClique
      let φ := paleyAffineIso hF (h4 ha hb hne)
      refine Sigma.ext ?_ (heq_of_eq rfl); ext x
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase, ne_eq]
      constructor
      · rintro (rfl | rfl | ⟨_, ⟨u, ⟨_, _, huc⟩, rfl⟩, rfl⟩)
        · exact ha
        · exact hb
        · simpa [φ.symm_apply_apply] using huc
      · intro hxc; by_cases hxa : x = a
        · exact Or.inl hxa
        · by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          · exact Or.inr (Or.inr ⟨φ x, ⟨x, ⟨hxb, hxa, hxc⟩, rfl⟩, φ.symm_apply_apply x⟩)
    · rintro ⟨⟨a, b⟩, q⟩ hy
      obtain ⟨hab_mem, hq⟩ := Finset.mem_product.mp hy
      have hab : (paleyGraph F hF).Adj a b := (Finset.mem_filter.mp hab_mem).2
      have hqmem := Finset.mem_filter.mp hq; let φ := paleyAffineIso hF hab
      refine Prod.ext rfl ?_; ext u
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_insert, ne_eq]
      constructor
      · rintro ⟨x, ⟨hxb, hxa, hxc⟩, rfl⟩
        rcases hxc with rfl | rfl | ⟨v, hv, rfl⟩
        · exact (hxa rfl).elim
        · exact (hxb rfl).elim
        · simpa [φ.apply_symm_apply] using hv
      · intro hu
        have hcomm := (SimpleGraph.mem_commonNeighbors _).mp (Set.mem_toFinset.mp (hqmem.2 hu))
        refine ⟨φ.symm u, ⟨?_, ?_, Or.inr (Or.inr ⟨u, hu, rfl⟩)⟩, φ.apply_symm_apply u⟩
        · intro heq; have hb := congrArg φ heq; dsimp [φ] at hb
          rw [paleyAffineIso_apply_right hF hab, φ.apply_symm_apply] at hb
          exact (paleyGraph F hF).loopless.irrefl 1 (hb ▸ hcomm.2)
        · intro heq; have ha := congrArg φ heq; dsimp [φ] at ha
          rw [paleyAffineIso_apply_left hF hab, φ.apply_symm_apply] at ha
          exact (paleyGraph F hF).loopless.irrefl 0 (ha ▸ hcomm.1)
  have h12 : 12 * #((paleyGraph F hF).cliqueFinset 4) = 2 * #(paleyGraph F hF).edgeFinset * #P₂ :=
    hcardL.symm.trans (hbij.trans hcardR)
  calc 24 * #((paleyGraph F hF).cliqueFinset 4) =
        2 * (12 * #((paleyGraph F hF).cliqueFinset 4)) := by ring
    _ = (4 * #(paleyGraph F hF).edgeFinset) * #P₂ := by rw [h12]; ring
    _ = Fintype.card F * (Fintype.card F - 1) * #P₂ := by
        rw [four_mul_card_edgeFinset_paleyGraph hF]

/-- Ordered adjacent pair count in the common neighborhood `S` of `0` and `1`:
`48 * #(G.cliqueFinset 4) = |F| * (|F| - 1) * #{(u, v) ∈ S ×ˢ S | G.Adj u v}`. -/
theorem fortyEight_mul_card_cliqueFinset_four_paleyGraph (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] :
    48 * #((paleyGraph F hF).cliqueFinset 4) =
      Fintype.card F * (Fintype.card F - 1) *
        #((((paleyGraph F hF).commonNeighbors 0 1).toFinset ×ˢ
          ((paleyGraph F hF).commonNeighbors 0 1).toFinset).filter
            fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) := by
  let S := ((paleyGraph F hF).commonNeighbors 0 1).toFinset
  let P₂ := ((paleyGraph F hF).cliqueFinset 2).filter fun p ↦ p ⊆ S
  let O₀₁ := (S ×ˢ S).filter fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2
  have hcard1 : #(P₂.sigma fun p ↦ p.offDiag) = 2 * #P₂ := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun p hp ↦ by
      rw [Finset.offDiag_card,
        (SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hp).1).card_eq],
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hbij : #(P₂.sigma fun p ↦ p.offDiag) = #O₀₁ := Finset.card_bij' (fun x _ ↦ x.2)
    (fun p _ ↦ ⟨{p.1, p.2}, p⟩)
    (fun ⟨p, a, b⟩ hx ↦ by
      obtain ⟨hp, hab⟩ := Finset.mem_sigma.mp hx
      obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab; have hpm := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpm.2 ha, hpm.2 hb⟩,
        (SimpleGraph.mem_cliqueFinset_iff.mp hpm.1).isClique ha hb hne⟩)
    (fun ⟨a, b⟩ hp ↦ by
      obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp; dsimp only at hadj
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hprod
      have hcl : (paleyGraph F hF).IsClique ({a, b} : Finset F) := fun x hx y hy hxy ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
          first | exact (hxy rfl).elim | exact hadj | exact hadj.symm
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨SimpleGraph.mem_cliqueFinset_iff.mpr
        ⟨hcl, Finset.card_pair hadj.ne⟩, fun x hx ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption⟩,
        Finset.mem_offDiag.mpr ⟨Finset.mem_insert_self _ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hadj.ne⟩⟩)
    (fun ⟨p, a, b⟩ hx ↦ by
      obtain ⟨hp, hab⟩ := Finset.mem_sigma.mp hx; obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
      have hsub : ({a, b} : Finset F) ⊆ p := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ha
        · rcases Finset.mem_singleton.mp hz with rfl; exact hb
      exact Sigma.ext (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_pair hne,
          (SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp hp).1).card_eq]))
        (heq_of_eq rfl)) (fun _ _ ↦ rfl)
  calc 48 * #((paleyGraph F hF).cliqueFinset 4) =
        2 * (24 * #((paleyGraph F hF).cliqueFinset 4)) := by ring
    _ = Fintype.card F * (Fintype.card F - 1) * (2 * #P₂) := by
        rw [twentyFour_mul_card_cliqueFinset_four_paleyGraph hF]; ring
    _ = Fintype.card F * (Fintype.card F - 1) * #O₀₁ := by rw [hbij.symm.trans hcard1]

private lemma two_mul_orderedPairs_commonNeighbors (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] :
    (2 : ℤ) * #((((paleyGraph F hF).commonNeighbors 0 1).toFinset ×ˢ
        ((paleyGraph F hF).commonNeighbors 0 1).toFinset).filter
          fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) =
      (#((paleyGraph F hF).commonNeighbors 0 1).toFinset : ℤ) *
        ((#((paleyGraph F hF).commonNeighbors 0 1).toFinset : ℤ) - 1) +
        ∑ u ∈ ((paleyGraph F hF).commonNeighbors 0 1).toFinset,
          ∑ v ∈ ((paleyGraph F hF).commonNeighbors 0 1).toFinset, quadraticChar F (u - v) := by
  let S := ((paleyGraph F hF).commonNeighbors 0 1).toFinset
  have hpt : ∀ p ∈ S.offDiag, (1 + quadraticChar F (p.1 - p.2)) =
      if (paleyGraph F hF).Adj p.1 p.2 then (2 : ℤ) else 0 := fun ⟨u, v⟩ hp ↦ by
    have huv : u ≠ v := (Finset.mem_offDiag.mp hp).2.2
    by_cases hadj : (paleyGraph F hF).Adj u v
    · rw [ite_eq_left hadj, (paleyGraph_adj_iff_quadraticChar_eq_one hF).mp hadj]; ring
    · have hq : quadraticChar F (u - v) = -1 := by
        rw [quadraticChar_eq_neg_one_iff_not_one (sub_ne_zero.mpr huv)]
        exact fun h1 ↦ hadj ((paleyGraph_adj_iff_quadraticChar_eq_one hF).mpr h1)
      rw [ite_eq_right hadj, hq]; ring
  have hLHS : ∑ p ∈ S.offDiag, (1 + quadraticChar F (p.1 - p.2)) =
      (#S : ℤ) * ((#S : ℤ) - 1) + ∑ u ∈ S, ∑ v ∈ S, quadraticChar F (u - v) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.offDiag_card, nsmul_eq_mul, mul_one]
    have hcard : ((#S * #S - #S : ℕ) : ℤ) = (#S : ℤ) * ((#S : ℤ) - 1) := by
      zify [Nat.le_mul_self #S]; ring
    have hsplit : ∑ p ∈ S ×ˢ S, quadraticChar F (p.1 - p.2) =
        ∑ p ∈ S.offDiag, quadraticChar F (p.1 - p.2) +
          ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 ≠ p.2), quadraticChar F (p.1 - p.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (S ×ˢ S) (fun p ↦ p.1 ≠ p.2)]
      congr 1; exact Finset.sum_congr (by ext ⟨u, v⟩; simp [Finset.mem_offDiag]; tauto)
        (fun _ _ ↦ rfl)
    have hdiag : ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ p.1 ≠ p.2),
        quadraticChar F (p.1 - p.2) = 0 := Finset.sum_eq_zero fun ⟨u, v⟩ h ↦ by
      rw [not_ne_iff.mp (Finset.mem_filter.mp h).2, sub_self, quadraticChar_zero]
    rw [Finset.sum_product] at hsplit; rw [hcard]; linarith
  have hRHS : ∑ p ∈ S.offDiag, (1 + quadraticChar F (p.1 - p.2)) =
      (2 : ℤ) * #((S ×ˢ S).filter fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) := by
    have hset : S.offDiag.filter (fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) =
        (S ×ˢ S).filter (fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_product]
      exact ⟨fun ⟨⟨hu, hv, _⟩, hadj⟩ ↦ ⟨⟨hu, hv⟩, hadj⟩,
        fun ⟨⟨hu, hv⟩, hadj⟩ ↦ ⟨⟨hu, hv, hadj.ne⟩, hadj⟩⟩
    rw [Finset.sum_congr rfl hpt, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      add_zero, nsmul_eq_mul, mul_comm _ (2 : ℤ), hset]
  exact hRHS.symm.trans hLHS

private def paleyWeight (u : F) : ℤ := (1 + quadraticChar F u) * (1 + quadraticChar F (u - 1))

variable (F) in
private def paleyDoubleWeightSum : ℤ :=
  ∑ u : F, ∑ v : F, paleyWeight u * paleyWeight v * quadraticChar F (u - v)

private lemma mem_commonNeighbors_zero_one_iff (hF : Fintype.card F % 4 = 1) (u : F) :
    u ∈ (paleyGraph F hF).commonNeighbors 0 1 ↔
      quadraticChar F u = 1 ∧ quadraticChar F (u - 1) = 1 := by
  have hneg := quadraticChar_neg_one_eq_one hF
  rw [SimpleGraph.mem_commonNeighbors, paleyGraph_adj_iff_quadraticChar_eq_one hF,
    paleyGraph_adj_iff_quadraticChar_eq_one hF, zero_sub,
    show -u = (-1 : F) * u by ring, show (1 : F) - u = (-1 : F) * (u - 1) by ring]
  simp only [map_mul, hneg, one_mul]

private lemma paleyWeight_eq_split (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] (u : F) :
    paleyWeight u =
      (if u ∈ ((paleyGraph F hF).commonNeighbors 0 1).toFinset then (4 : ℤ) else 0) +
        (if u = 0 then (2 : ℤ) else 0) + (if u = 1 then (2 : ℤ) else 0) := by
  have hneg := quadraticChar_neg_one_eq_one hF
  by_cases hu0 : u = 0
  · subst hu0
    have hnot : (0 : F) ∉ ((paleyGraph F hF).commonNeighbors 0 1).toFinset := by
      simp [mem_commonNeighbors_zero_one_iff hF]
    simp [paleyWeight, hnot, hneg, zero_ne_one]
  · by_cases hu1 : u = 1
    · subst hu1
      have hnot : (1 : F) ∉ ((paleyGraph F hF).commonNeighbors 0 1).toFinset := by
        simp [mem_commonNeighbors_zero_one_iff hF]
      simp [paleyWeight, hnot, one_ne_zero]
    · simp only [paleyWeight, Set.mem_toFinset, mem_commonNeighbors_zero_one_iff hF,
        hu0, hu1, ite_false, add_zero]
      rcases quadraticChar_dichotomy hu0 with h0 | h0 <;>
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hu1) with h1 | h1 <;> simp [h0, h1]

private lemma thirtyTwo_mul_O01_eq_doubleWeightSum (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] :
    (32 : ℤ) * #((((paleyGraph F hF).commonNeighbors 0 1).toFinset ×ˢ
        ((paleyGraph F hF).commonNeighbors 0 1).toFinset).filter
          fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) =
      paleyDoubleWeightSum F + (Fintype.card F : ℤ) ^ 2 - 22 * (Fintype.card F : ℤ) + 77 := by
  let S := ((paleyGraph F hF).commonNeighbors 0 1).toFinset
  have hS_card : (#S : ℤ) = ((Fintype.card F - 5) / 4 : ℕ) := by
    rw [Set.toFinset_card, (isSRGWith_paleyGraph hF).of_adj 0 1 (paleyGraph_adj_zero_one hF)]
  have h4S : 4 * (#S : ℤ) = (Fintype.card F : ℤ) - 5 := by
    have h5 : 5 ≤ Fintype.card F := card_ge_five_of_card_mod_four_eq_one hF; rw [hS_card]; omega
  have hneg := quadraticChar_neg_one_eq_one hF
  have hW : paleyDoubleWeightSum F =
      16 * ∑ u ∈ S, ∑ v ∈ S, quadraticChar F (u - v) + 32 * (#S : ℤ) + 8 := by
    let fS : F → ℤ := fun u ↦ if u ∈ S then 4 else 0
    let f0 : F → ℤ := fun u ↦ if u = 0 then 2 else 0
    let f1 : F → ℤ := fun u ↦ if u = 1 then 2 else 0
    have hSS : ∑ u : F, ∑ v : F, fS u * fS v * quadraticChar F (u - v) =
        16 * ∑ u ∈ S, ∑ v ∈ S, quadraticChar F (u - v) := by
      have h1 : ∀ u : F, ∑ v : F, fS u * fS v * quadraticChar F (u - v) =
          if u ∈ S then 16 * ∑ v ∈ S, quadraticChar F (u - v) else 0 := fun u ↦ by
        simp_rw [fS]; by_cases hu : u ∈ S
        · rw [ite_eq_left hu, ite_eq_left hu]
          simp_rw [show ∀ v : F, (4 : ℤ) * (if v ∈ S then (4 : ℤ) else 0) *
              quadraticChar F (u - v) =
              if v ∈ S then 16 * quadraticChar F (u - v) else 0 from
            fun v ↦ by split_ifs <;> ring]
          rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
        · simp_rw [ite_eq_right hu]; simp
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
    have hSa : ∀ a : F, (∀ u ∈ S, quadraticChar F (u - a) = 1) →
        ∑ u : F, ∑ v : F, fS u * (if v = a then (2 : ℤ) else 0) * quadraticChar F (u - v) =
          8 * (#S : ℤ) := fun a ha ↦ by
      have h1 : ∀ u : F, ∑ v : F, fS u * (if v = a then (2 : ℤ) else 0) * quadraticChar F (u - v) =
          if u ∈ S then 8 * quadraticChar F (u - a) else 0 := fun u ↦ by
        simp_rw [show ∀ v : F, fS u * (if v = a then (2 : ℤ) else 0) * quadraticChar F (u - v) =
            if v = a then fS u * 2 * quadraticChar F (u - a) else 0 from fun v ↦ by
          by_cases hv : v = a <;> simp [hv], Finset.sum_ite_eq', Finset.mem_univ, ite_true, fS]
        split_ifs <;> ring
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      rw [Finset.sum_congr rfl fun u hu ↦ by rw [ha u hu, mul_one]]; simp [mul_comm]
    have haS : ∀ a : F, (∀ u ∈ S, quadraticChar F (u - a) = 1) →
        ∑ u : F, ∑ v : F, (if u = a then (2 : ℤ) else 0) * fS v * quadraticChar F (u - v) =
          8 * (#S : ℤ) := fun a ha ↦ by
      rw [Finset.sum_comm]
      simp_rw [show ∀ v u : F, (if u = a then (2 : ℤ) else 0) * fS v * quadraticChar F (u - v) =
          fS v * (if u = a then (2 : ℤ) else 0) * quadraticChar F (v - u) from fun v u ↦ by
        rw [show v - u = (-1 : F) * (u - v) by ring, map_mul, hneg, one_mul]; ring]
      exact hSa a ha
    have hpt : ∀ a b : F, ∑ u : F, ∑ v : F, (if u = a then (2 : ℤ) else 0) *
        (if v = b then (2 : ℤ) else 0) * quadraticChar F (u - v) =
        4 * quadraticChar F (a - b) := fun a b ↦ by
      have h1 : ∀ u : F, ∑ v : F, (if u = a then (2 : ℤ) else 0) *
          (if v = b then (2 : ℤ) else 0) * quadraticChar F (u - v) =
          if u = a then 4 * quadraticChar F (a - b) else 0 := fun u ↦ by
        simp_rw [show ∀ v : F, (if u = a then (2 : ℤ) else 0) * (if v = b then (2 : ℤ) else 0) *
            quadraticChar F (u - v) =
            if v = b then (if u = a then 2 else 0) * 2 * quadraticChar F (u - b) else 0 from
          fun v ↦ by by_cases hv : v = b <;> simp [hv],
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_cases hu : u = a
        · rw [ite_eq_left hu, ite_eq_left hu, hu]; ring
        · rw [ite_eq_right hu, ite_eq_right hu]; ring
      simp_rw [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hSu0 : ∀ u ∈ S, quadraticChar F (u - 0) = 1 := fun u hu ↦ by
      simpa using ((mem_commonNeighbors_zero_one_iff hF u).mp (Set.mem_toFinset.mp hu)).1
    have hSu1 : ∀ u ∈ S, quadraticChar F (u - 1) = 1 := fun u hu ↦
      ((mem_commonNeighbors_zero_one_iff hF u).mp (Set.mem_toFinset.mp hu)).2
    unfold paleyDoubleWeightSum
    simp_rw [fun u v ↦ show paleyWeight u * paleyWeight v * quadraticChar F (u - v) =
        (fS u * fS v * quadraticChar F (u - v)) + (fS u * f0 v * quadraticChar F (u - v)) +
        (fS u * f1 v * quadraticChar F (u - v)) + (f0 u * fS v * quadraticChar F (u - v)) +
        (f1 u * fS v * quadraticChar F (u - v)) + (f0 u * f0 v * quadraticChar F (u - v)) +
        (f0 u * f1 v * quadraticChar F (u - v)) + (f1 u * f0 v * quadraticChar F (u - v)) +
        (f1 u * f1 v * quadraticChar F (u - v)) by
      rw [paleyWeight_eq_split hF u, paleyWeight_eq_split hF v]; ring, Finset.sum_add_distrib]
    rw [hSS, hSa 0 hSu0, hSa 1 hSu1, haS 0 hSu0, haS 1 hSu1,
      hpt 0 0, hpt 0 1, hpt 1 0, hpt 1 1]; simp [hneg]; ring
  have hO := two_mul_orderedPairs_commonNeighbors hF; nlinarith [h4S]

private def paleyUnitPairEquiv (hF : ringChar F ≠ 2) (u : F) :
    {t : Fˣ // ((t : F) + (t : F)⁻¹) ^ 2 = 4 * u} ≃
      {r : F // r ^ 2 = u} × {s : F // s ^ 2 = u - 1} :=
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  { toFun := fun ⟨t, ht⟩ ↦
      have h2inv : (2⁻¹ : F) ^ 2 = 4⁻¹ := by rw [inv_pow, show (2 : F) ^ 2 = 4 by norm_num]
      ⟨⟨((t : F) + (t : F)⁻¹) * 2⁻¹, by
          rw [mul_pow, ht, h2inv, mul_comm, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]⟩,
       ⟨((t : F) - (t : F)⁻¹) * 2⁻¹, by
          have hsq : ((t : F) - (t : F)⁻¹) ^ 2 = ((t : F) + (t : F)⁻¹) ^ 2 - 4 := by
            linear_combination -4 * mul_inv_cancel₀ t.ne_zero
          rw [mul_pow, hsq, ht, h2inv]; field_simp [h4]⟩⟩
    invFun := fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ↦
      ⟨Units.mk (r + s) (r - s) (by linear_combination hr - hs) (by linear_combination hr - hs), by
        have hr0 : r + s ≠ 0 := fun h ↦ by
          have hmul : (r + s) * (r - s) = 1 := by linear_combination hr - hs
          rw [h, zero_mul] at hmul
          exact zero_ne_one hmul
        have hinv : (r + s)⁻¹ = r - s :=
          mul_left_cancel₀ hr0 (by rw [mul_inv_cancel₀ hr0]; linear_combination -hr + hs)
        rw [Units.val_mk, hinv]; linear_combination 4 * hr⟩
    left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (Units.ext (by
      rw [Units.val_mk]; have ht0 : (t : F) ≠ 0 := t.ne_zero; field_simp [h2, ht0]; ring))
    right_inv := fun ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ ↦ by
      have hrs0 : r + s ≠ 0 := fun h ↦ by
        have hmul : (r + s) * (r - s) = 1 := by linear_combination hr - hs
        rw [h, zero_mul] at hmul
        exact zero_ne_one hmul
      have hinv : (r + s)⁻¹ = r - s :=
        mul_left_cancel₀ hrs0 (by rw [mul_inv_cancel₀ hrs0]; linear_combination -hr + hs)
      exact Prod.ext (Subtype.ext (by simp only [hinv]; field_simp [h2]; ring))
        (Subtype.ext (by simp only [hinv]; field_simp [h2]; ring)) }

private lemma paleyWeight_eq_card_units_sq (hF : ringChar F ≠ 2) (u : F) :
    paleyWeight u = Fintype.card {t : Fˣ // ((t : F) + (t : F)⁻¹) ^ 2 = 4 * u} := by
  rw [Fintype.card_congr (paleyUnitPairEquiv hF u), Fintype.card_prod, paleyWeight]; push_cast
  have hcard : ∀ a : F, (Fintype.card {x : F // x ^ 2 = a} : ℤ) = 1 + quadraticChar F a :=
    fun a ↦ by
    let eqv : {x : F // x ^ 2 = a} ≃ ({x : F | x ^ 2 = a}.toFinset) :=
      { toFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mpr x.2⟩
        invFun := fun x ↦ ⟨x.1, Set.mem_toFinset.mp x.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr eqv, Fintype.card_coe, quadraticChar_card_sqrts hF a, add_comm]
  rw [hcard u, hcard (u - 1)]

private lemma sum_units_sq_eq_sum_units_mul (hF : ringChar F ≠ 2) (g : F → ℤ) :
    ∑ t : Fˣ, g ((t : F) ^ 2) = ∑ x : Fˣ, (1 + quadraticChar F x) * g x := by
  have h1 := sum_units_add_zero (fun t : F ↦ g (t ^ 2))
  have h2 : ∑ t : F, g (t ^ 2) = ∑ x : F, (1 + quadraticChar F x) * g x := by
    simpa only [one_mul, smul_eq_mul] using TauCeti.sum_comp_mul_sq hF one_ne_zero g
  have h3 := sum_units_add_zero (fun x : F ↦ (1 + quadraticChar F x) * g x)
  rw [zero_pow two_ne_zero] at h1; rw [quadraticChar_zero, add_zero, one_mul] at h3; linarith

private lemma sum_units_collapse_four (hF : ringChar F ≠ 2) (f : F → ℤ) :
    ∑ u : F, (∑ t : Fˣ, if ((t : F) + (t : F)⁻¹) ^ 2 = 4 * u then (1 : ℤ) else 0) * f u =
      ∑ t : Fˣ, f (((t : F) + (t : F)⁻¹) ^ 2 * 4⁻¹) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let u₀ : F := ((t : F) + (t : F)⁻¹) ^ 2 * 4⁻¹
  have hu₀ : ((t : F) + (t : F)⁻¹) ^ 2 = 4 * u₀ := by dsimp [u₀]; field_simp [h4]
  have hpt : ∀ u : F, (if ((t : F) + (t : F)⁻¹) ^ 2 = 4 * u then f u else 0) =
      if u = u₀ then f u₀ else 0 := fun u ↦ by
    by_cases hu : u = u₀
    · subst hu; simp [hu₀]
    · have hne : ((t : F) + (t : F)⁻¹) ^ 2 ≠ 4 * u := fun h ↦
        hu (mul_left_cancel₀ h4 (hu₀.symm.trans h)).symm
      simp [hne, hu]
  simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; rfl

private lemma paleyDoubleWeightSum_eq_units_sq (hF : Fintype.card F % 4 = 1) :
    paleyDoubleWeightSum F =
      ∑ x : Fˣ, ∑ y : Fˣ,
        (1 + quadraticChar F x) * (1 + quadraticChar F y) *
          quadraticChar F ((x - y) * (x * y - 1)) := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hq4 : quadraticChar F 4 = 1 := by rw [show (4 : F) = 2 ^ 2 by ring, quadraticChar_sq_one' h2]
  have hsplit : ∀ a : F, paleyWeight a =
      ∑ t : Fˣ, if ((t : F) + (t : F)⁻¹) ^ 2 = 4 * a then (1 : ℤ) else 0 := fun a ↦ by
    rw [paleyWeight_eq_card_units_sq hodd a, Finset.sum_boole, Fintype.card_subtype]
  have hW1 : paleyDoubleWeightSum F =
      ∑ t : Fˣ, ∑ s : Fˣ, quadraticChar F (((t : F) + (t : F)⁻¹) ^ 2 -
        ((s : F) + (s : F)⁻¹) ^ 2) := by
    unfold paleyDoubleWeightSum; simp_rw [hsplit]
    have hstep1 : ∑ u : F, ∑ v : F,
        (∑ t : Fˣ, if ((t : F) + (t : F)⁻¹) ^ 2 = 4 * u then (1 : ℤ) else 0) *
          (∑ s : Fˣ, if ((s : F) + (s : F)⁻¹) ^ 2 = 4 * v then (1 : ℤ) else 0) *
            quadraticChar F (u - v) =
        ∑ u : F, (∑ t : Fˣ, if ((t : F) + (t : F)⁻¹) ^ 2 = 4 * u then (1 : ℤ) else 0) *
          ∑ s : Fˣ, quadraticChar F (u - ((s : F) + (s : F)⁻¹) ^ 2 * 4⁻¹) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_; simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1; exact sum_units_collapse_four hodd (fun v ↦ quadraticChar F (u - v))
    rw [hstep1, sum_units_collapse_four hodd]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hmul : (((t : F) + (t : F)⁻¹) ^ 2 * 4⁻¹ - ((s : F) + (s : F)⁻¹) ^ 2 * 4⁻¹) * 4 =
        ((t : F) + (t : F)⁻¹) ^ 2 - ((s : F) + (s : F)⁻¹) ^ 2 := by field_simp [h4]
    rw [← hmul, map_mul, hq4, mul_one]
  have hW2 : ∑ t : Fˣ, ∑ s : Fˣ, quadraticChar F (((t : F) + (t : F)⁻¹) ^ 2 -
        ((s : F) + (s : F)⁻¹) ^ 2) =
      ∑ t : Fˣ, ∑ s : Fˣ,
        quadraticChar F (((t : F) ^ 2 - (s : F) ^ 2) * ((t : F) ^ 2 * (s : F) ^ 2 - 1)) := by
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hts0 : (t : F) * (s : F) ≠ 0 := mul_ne_zero t.ne_zero s.ne_zero
    have hid : ((t : F) + (t : F)⁻¹) ^ 2 - ((s : F) + (s : F)⁻¹) ^ 2 =
        (((t : F) ^ 2 - (s : F) ^ 2) * ((t : F) ^ 2 * (s : F) ^ 2 - 1)) *
          (((t : F) * (s : F))⁻¹) ^ 2 := by
      have ht0 : (t : F) ≠ 0 := t.ne_zero; have hs0 : (s : F) ≠ 0 := s.ne_zero
      field_simp [ht0, hs0]; ring
    rw [hid, map_mul, quadraticChar_sq_one' (inv_ne_zero hts0), mul_one]
  rw [hW1, hW2]
  simp_rw [sum_units_sq_eq_sum_units_mul hodd (fun x : F ↦
    ∑ s : Fˣ, quadraticChar F ((x - (s : F) ^ 2) * (x * (s : F) ^ 2 - 1)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_units_sq_eq_sum_units_mul hodd (fun y : F ↦ quadraticChar F ((x - y) * (x * y - 1))),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma sum_units_quadraticChar_inner (hF : Fintype.card F % 4 = 1) (x : Fˣ) :
    ∑ y : Fˣ, quadraticChar F ((x - y) * (x * y - 1)) =
      -2 * quadraticChar F x +
        if (x : F) ^ 2 = 1 then (Fintype.card F : ℤ) * quadraticChar F x else 0 := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have hneg := quadraticChar_neg_one_eq_one hF
  have hfull : ∑ y : F, quadraticChar F ((x - y) * (x * y - 1)) =
      -quadraticChar F x +
        if (x : F) ^ 2 = 1 then (Fintype.card F : ℤ) * quadraticChar F x else 0 := by
    have hsub : ∑ y : F, quadraticChar F ((x - y) * (x * y - 1)) =
        ∑ u : F, quadraticChar F (u * (-x * u + ((x : F) ^ 2 - 1))) := by
      rw [← (Equiv.subLeft (x : F)).sum_comp]
      exact Finset.sum_congr rfl fun u _ ↦ by simp only [Equiv.subLeft_apply]; congr 1; ring
    rw [hsub, sum_quadraticChar_mul_linear hodd (-(x : F)) ((x : F) ^ 2 - 1),
      show -(x : F) = (-1 : F) * x by ring, map_mul, hneg, one_mul]
    simp only [sub_eq_zero]
  have hsplit : quadraticChar F x + ∑ y : Fˣ, quadraticChar F ((x - y) * (x * y - 1)) =
      ∑ y : F, quadraticChar F ((x - y) * (x * y - 1)) := by
    have h0 : quadraticChar F (((x : F) - 0) * ((x : F) * 0 - 1)) = quadraticChar F x := by
      rw [sub_zero, mul_zero, zero_sub, mul_neg_one, show -(x : F) = (-1 : F) * x by ring,
        map_mul, hneg, one_mul]
    simpa only [h0] using sum_units_add_zero (fun y : F ↦ quadraticChar F ((x - y) * (x * y - 1)))
  linarith

private lemma sum_units_ite_sq_eq_one (hF : ringChar F ≠ 2) (c : ℤ) :
    ∑ x : Fˣ, (if (x : F) ^ 2 = 1 then c else 0) = 2 * c := by
  have htwo : (1 : Fˣ) ≠ -1 := fun h ↦
    Ring.two_ne_zero hF (by linear_combination (by simpa using congrArg Units.val h : (1 : F) = -1))
  have hpt : ∀ x : Fˣ, (if (x : F) ^ 2 = 1 then c else 0) =
      (if x = 1 then c else 0) + (if x = -1 then c else 0) := fun x ↦ by
    have hsq1 : ((x : F) ^ 2 = 1) ↔ (x = 1 ∨ x = -1) := by
      rw [sq_eq_one_iff, Units.ext_iff, Units.ext_iff]; simp
    simp only [hsq1]
    by_cases h1 : x = 1
    · subst h1; simp [htwo]
    · by_cases h2 : x = -1
      · subst h2; simp [htwo.symm]
      · simp [h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring

private lemma paleyDoubleWeightSum_expand (hF : Fintype.card F % 4 = 1) :
    paleyDoubleWeightSum F =
      2 * (Fintype.card F : ℤ) + 4 +
        ∑ x : Fˣ, ∑ y : Fˣ, quadraticChar F (x * y * (x - y) * (x * y - 1)) := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have hneg := quadraticChar_neg_one_eq_one hF
  have hW1 : ∑ x : Fˣ, ∑ y : Fˣ, quadraticChar F ((x - y) * (x * y - 1)) =
      2 * (Fintype.card F : ℤ) := by
    simp_rw [sum_units_quadraticChar_inner hF, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsumx : ∑ x : Fˣ, quadraticChar F x = 0 := by
      have h0 := sum_units_add_zero (quadraticChar F)
      rw [quadraticChar_zero, zero_add, quadraticChar_sum_zero hodd] at h0; exact h0
    have hite :
        ∑ x : Fˣ, (if (x : F) ^ 2 = 1 then (Fintype.card F : ℤ) * quadraticChar F x else 0) =
        ∑ x : Fˣ, (if (x : F) ^ 2 = 1 then (Fintype.card F : ℤ) else 0) :=
      Finset.sum_congr rfl fun x _ ↦ by
        split_ifs with hx
        · have hq : quadraticChar F x = 1 := by
            rcases sq_eq_one_iff.mp hx with h1 | h1 <;> rw [h1]
            · exact map_one _
            · exact hneg
          rw [hq, mul_one]
        · rfl
    rw [hsumx, mul_zero, zero_add, hite, sum_units_ite_sq_eq_one hodd]
  have hW2 : ∑ x : Fˣ, ∑ y : Fˣ,
      quadraticChar F x * quadraticChar F ((x - y) * (x * y - 1)) = 2 := by
    have hstep : ∀ x : Fˣ,
        ∑ y : Fˣ, quadraticChar F x * quadraticChar F ((x - y) * (x * y - 1)) =
          -2 + if (x : F) ^ 2 = 1 then (Fintype.card F : ℤ) else 0 := fun x ↦ by
      rw [← Finset.mul_sum, sum_units_quadraticChar_inner hF x]
      have hxsq : quadraticChar F x * quadraticChar F x = 1 := by
        rw [← sq, quadraticChar_sq_one x.ne_zero]
      split_ifs with h
      · linear_combination (-(2 : ℤ) + (Fintype.card F : ℤ)) * hxsq
      · linear_combination (-2 : ℤ) * hxsq
    simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_units, sum_units_ite_sq_eq_one hodd]; zify [Fintype.card_pos (α := F)]; ring
  have hW3 : ∑ x : Fˣ, ∑ y : Fˣ,
      quadraticChar F y * quadraticChar F ((x - y) * (x * y - 1)) = 2 := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ y x : Fˣ, quadraticChar F ((x - y) * (x * y - 1)) =
        quadraticChar F ((y - x) * (y * x - 1)) from fun y x ↦ by
      rw [show ((x : F) - y) * (x * y - 1) = (-1 : F) * ((y - x) * (y * x - 1)) by ring,
        map_mul, hneg, one_mul]]
    exact hW2
  rw [paleyDoubleWeightSum_eq_units_sq hF]
  simp_rw [fun x y : Fˣ ↦ show (1 + quadraticChar F x) * (1 + quadraticChar F y) *
      quadraticChar F ((x - y) * (x * y - 1)) =
        quadraticChar F ((x - y) * (x * y - 1)) +
        quadraticChar F x * quadraticChar F ((x - y) * (x * y - 1)) +
        quadraticChar F y * quadraticChar F ((x - y) * (x * y - 1)) +
        quadraticChar F (x * y * (x - y) * (x * y - 1)) from by simp only [map_mul]; ring,
    Finset.sum_add_distrib]
  rw [hW1, hW2, hW3]; ring

private lemma sum_units_sq_char_four {R : Type*} [CommRing R] [IsDomain R]
    (hF : Fintype.card F % 4 = 1) {χ₄ : MulChar F R} (hχ₄ : orderOf χ₄ = 4)
    (hχ₄_sq : χ₄ ^ 2 = (quadraticChar F).ringHomComp (Int.castRingHom R)) (g : F → R) :
    ∑ x : Fˣ, (quadraticChar F x : R) * g ((x : F) ^ 2) = ∑ c : F, (χ₄ c + χ₄⁻¹ c) * g c := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have hneg := quadraticChar_neg_one_eq_one hF
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have hχ₄_pow4 : χ₄ ^ 4 = 1 := by rw [← hχ₄, pow_orderOf_eq_one]
  have hχ₄_inv : χ₄⁻¹ = χ₄ ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hχ₄_pow4])
  have hfib : ∀ c : F,
      (∑ x : Fˣ, if (x : F) ^ 2 = c then (quadraticChar F x : R) * g c else 0) =
        (χ₄ c + χ₄⁻¹ c) * g c := fun c ↦ by
    by_cases hc0 : c = 0
    · subst hc0; simp [pow_ne_zero 2, MulChar.map_zero, hχ₄_inv]
    · by_cases hsq : IsSquare c
      · obtain ⟨r, hr⟩ := hsq
        let u : Fˣ := Units.mk0 r (fun h0 ↦ hc0 (by rw [hr, h0, mul_zero]))
        have hu2 : (u : F) ^ 2 = c := by simp [u, sq, hr]
        have hum : u ≠ -u := fun h ↦ mul_ne_zero h2 u.ne_zero
          (by linear_combination (by simpa using congrArg Units.val h : (u : F) = -(u : F)))
        have hset : ∀ x : Fˣ, ((x : F) ^ 2 = c) ↔ (x = u ∨ x = -u) := fun x ↦ by
          rw [← hu2, sq_eq_sq_iff_eq_or_eq_neg, Units.ext_iff, Units.ext_iff]; simp
        have hpt : ∀ x : Fˣ,
            (if (x : F) ^ 2 = c then (quadraticChar F x : R) * g c else 0) =
              (if x = u then (quadraticChar F u : R) * g c else 0) +
                (if x = -u then (quadraticChar F u : R) * g c else 0) := fun x ↦ by
          simp only [hset x]; by_cases h1 : x = u
          · subst h1; simp [hum]
          · by_cases h2u : x = -u
            · subst h2u
              have hneg_u : quadraticChar F (-(u : F)) = quadraticChar F u := by
                rw [show -(u : F) = (-1 : F) * u by ring, map_mul, hneg, one_mul]
              simp [hum.symm, hneg_u]
            · simp [h1, h2u]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        have hχc : χ₄ c = (quadraticChar F u : R) := by
          rw [← hu2, sq, map_mul, ← sq, ← MulChar.pow_apply' χ₄ two_ne_zero, hχ₄_sq]; rfl
        have hχinv : χ₄⁻¹ c = (quadraticChar F u : R) := by
          rw [hχ₄_inv, MulChar.pow_apply' χ₄ (by norm_num), hχc,
            show (quadraticChar F u : R) ^ 3 = (quadraticChar F u : R) * (quadraticChar F u : R) ^ 2
              by ring,
            show (quadraticChar F u : R) ^ 2 = 1 from by
              simpa using congrArg (Int.cast : ℤ → R) (quadraticChar_sq_one u.ne_zero), mul_one]
        rw [hχc, hχinv]; ring
      · simp_rw [show ∀ x : Fˣ, (x : F) ^ 2 ≠ c from fun x h ↦ hsq ⟨x, by rw [← h, sq]⟩,
          ite_false, Finset.sum_const_zero]
        have hsq4 : χ₄ c ^ 2 = -1 := by
          rw [← MulChar.pow_apply' χ₄ two_ne_zero, hχ₄_sq]
          simp [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
        have hinv_neg : χ₄⁻¹ c = -χ₄ c := by
          rw [hχ₄_inv, MulChar.pow_apply' χ₄ (by norm_num),
            show χ₄ c ^ 3 = χ₄ c * (χ₄ c ^ 2) by ring, hsq4, mul_neg_one]
        rw [hinv_neg, add_neg_cancel, zero_mul]
  calc ∑ x : Fˣ, (quadraticChar F x : R) * g ((x : F) ^ 2)
      = ∑ x : Fˣ, ∑ c : F, if (x : F) ^ 2 = c then (quadraticChar F x : R) * g c else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp_rw [show ∀ c : F, (if (x : F) ^ 2 = c then (quadraticChar F x : R) * g c else 0) =
            if c = (x : F) ^ 2 then (quadraticChar F x : R) * g c else 0 from fun _ ↦ by
          simp only [eq_comm], Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ c : F, ∑ x : Fˣ, if (x : F) ^ 2 = c then (quadraticChar F x : R) * g c else 0 :=
        Finset.sum_comm
    _ = ∑ c : F, (χ₄ c + χ₄⁻¹ c) * g c := Finset.sum_congr rfl fun c _ ↦ hfib c

private lemma jacobiSum_four_quad_eq {R : Type*} [CommRing R] [IsDomain R]
    (hF : Fintype.card F % 4 = 1) {χ₄ : MulChar F R} (hχ₄ : orderOf χ₄ = 4)
    (hχ₄_sq : χ₄ ^ 2 = (quadraticChar F).ringHomComp (Int.castRingHom R)) :
    jacobiSum χ₄ ((quadraticChar F).ringHomComp (Int.castRingHom R)) =
      (quadraticChar F 2 : R) * jacobiSum χ₄ χ₄ := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have h4_ne : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hχ₄_ne1 : χ₄ ≠ 1 := fun h ↦ by simp [h] at hχ₄
  let χc := (quadraticChar F).ringHomComp (Int.castRingHom R)
  have hJ44 : jacobiSum χ₄ χ₄ = χ₄ 4⁻¹ * jacobiSum χ₄ χc := by
    let e : F ≃ F := (Equiv.addLeft 1).trans (Equiv.mulRight₀ 2⁻¹ (inv_ne_zero h2))
    have h1 : jacobiSum χ₄ χ₄ = χ₄ 4⁻¹ * ∑ s : F, χ₄ (1 - s ^ 2) := by
      rw [jacobiSum, ← Equiv.sum_comp e]
      simp_rw [show ∀ s : F, χ₄ (e s) * χ₄ (1 - e s) = χ₄ 4⁻¹ * χ₄ (1 - s ^ 2) from fun s ↦ by
        change χ₄ ((1 + s) * 2⁻¹) * χ₄ (1 - (1 + s) * 2⁻¹) = _
        rw [← map_mul, ← map_mul]; congr 1; field_simp [h2]; ring, Finset.mul_sum]
    have h2_sum : ∑ s : F, χ₄ (1 - s ^ 2) = jacobiSum χ₄ χc := by
      have hcomp := TauCeti.sum_comp_mul_sq hodd one_ne_zero (fun u ↦ χ₄ (1 - u))
      simp_rw [one_mul, add_smul, one_smul, zsmul_eq_mul, Finset.sum_add_distrib] at hcomp
      have hzero : ∑ u : F, χ₄ (1 - u) = 0 := by
        simpa only [Equiv.subLeft_apply] using
          (Equiv.subLeft 1).sum_comp χ₄ |>.trans (MulChar.sum_eq_zero_of_ne_one hχ₄_ne1)
      rw [hcomp, hzero, zero_add, jacobiSum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ by simp [χc]
    rw [h1, h2_sum]
  have h4_mul : χ₄ 4 * χ₄ 4⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h4_ne, map_one]
  have h4_eq : χ₄ 4 = (quadraticChar F 2 : R) := by
    rw [show (4 : F) = 2 ^ 2 by ring, sq, map_mul, ← sq,
      ← MulChar.pow_apply' χ₄ two_ne_zero, hχ₄_sq]; rfl
  calc jacobiSum χ₄ χc = (χ₄ 4 * χ₄ 4⁻¹) * jacobiSum χ₄ χc := by rw [h4_mul, one_mul]
    _ = χ₄ 4 * (χ₄ 4⁻¹ * jacobiSum χ₄ χc) := by ring
    _ = (quadraticChar F 2 : R) * jacobiSum χ₄ χ₄ := by rw [← hJ44, h4_eq]

private lemma eval_W4_in_cyclotomic_aux (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {4} ℚ K] (hF : Fintype.card F % 4 = 1) :
    ∃ x y : ℤ, Odd x ∧ Even y ∧ x ^ 2 + y ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : Fˣ, ∑ y : Fˣ, quadraticChar F (x * y * (x - y) * (x * y - 1)) =
        2 * (Fintype.card F : ℤ) - 4 * y ^ 2 := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one hF
  have hneg := quadraticChar_neg_one_eq_one hF; have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hodd
  have hζ := IsCyclotomicExtension.zeta_spec 4 ℚ K
  obtain ⟨χ₄, hχ₄⟩ := MulChar.exists_mulChar_orderOf F (n := 4)
    (by omega : 4 ∣ Fintype.card F - 1) hζ.toInteger_isPrimitiveRoot
  have hχ₄_pow4 : χ₄ ^ 4 = 1 := by rw [← hχ₄, pow_orderOf_eq_one]
  have hχ₄_inv : χ₄⁻¹ = χ₄ ^ 3 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hχ₄_pow4])
  let χc : MulChar F (NumberField.RingOfIntegers K) :=
    (quadraticChar F).ringHomComp (Int.castRingHom (NumberField.RingOfIntegers K))
  have hχ₄_sq : χ₄ ^ 2 = χc := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    refine (MulChar.eq_iff hg (χ₄ ^ 2) χc).mpr ?_
    have h4g : ((χ₄ ^ 2) g) ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, ← pow_mul, show 2 * 2 = 4 by rfl, hχ₄_pow4,
        MulChar.one_apply_coe]
    have h2g : (χ₄ ^ 2) g ≠ 1 := fun h1 ↦ by
      have hdvd := Nat.le_of_dvd two_pos (hχ₄ ▸ orderOf_dvd_of_pow_eq_one
        ((MulChar.eq_iff hg (χ₄ ^ 2) 1).mpr (by simpa using h1)))
      omega
    have hqg_ne1 : quadraticChar F g ≠ 1 := fun h1 ↦
      quadraticChar_ne_one hodd ((MulChar.eq_iff hg (quadraticChar F) 1).mpr (by simpa using h1))
    rw [(sq_eq_one_iff.mp h4g).resolve_left h2g]
    simp [χc, (quadraticChar_eq_neg_one_iff_not_one g.ne_zero).mpr hqg_ne1]
  let S : F → ℤ := fun c ↦ ∑ u : F, quadraticChar F (u * (u - 1) * (u - c))
  have hW4_cast :
      (∑ x : Fˣ, ∑ y : Fˣ, (quadraticChar F (x * y * (x - y) * (x * y - 1)) :
        NumberField.RingOfIntegers K)) =
      ∑ c : F, (χ₄ c + χ₄⁻¹ c) * (S c : NumberField.RingOfIntegers K) := by
    have hreidx : ∀ x : Fˣ,
        ∑ y : Fˣ, (quadraticChar F (x * y * (x - y) * (x * y - 1)) :
          NumberField.RingOfIntegers K) =
        (quadraticChar F x : NumberField.RingOfIntegers K) *
          (S ((x : F) ^ 2) : NumberField.RingOfIntegers K) := fun x ↦ by
      have h1 : ∑ y : Fˣ, (quadraticChar F (x * y * (x - y) * (x * y - 1)) :
            NumberField.RingOfIntegers K) =
          ∑ u : Fˣ, (quadraticChar F x : NumberField.RingOfIntegers K) *
            (quadraticChar F (u * (u - 1) * (u - (x : F) ^ 2)) :
              NumberField.RingOfIntegers K) := by
        refine Fintype.sum_bijective (Equiv.mulLeft x) (Equiv.mulLeft x).bijective _ _ fun y ↦ ?_
        have hpoly : (x : F) * y * (x - y) * (x * y - 1) =
            (-1 : F) * (x : F) * ((x * y) * (x * y - 1) * (x * y - (x : F) ^ 2)) *
              (x⁻¹ : F) ^ 2 := by
          have hx0 : (x : F) ≠ 0 := x.ne_zero; field_simp [hx0]; ring
        change (quadraticChar F ((x : F) * y * (x - y) * (x * y - 1)) :
            NumberField.RingOfIntegers K) = _
        rw [hpoly, map_mul, map_mul, map_mul, hneg, one_mul,
          quadraticChar_sq_one' (inv_ne_zero x.ne_zero), mul_one]; push_cast; rfl
      have h2 := sum_units_add_zero (fun u : F ↦
        (quadraticChar F x : NumberField.RingOfIntegers K) *
          (quadraticChar F (u * (u - 1) * (u - (x : F) ^ 2)) :
            NumberField.RingOfIntegers K))
      rw [zero_mul, zero_mul, quadraticChar_zero, Int.cast_zero, mul_zero, zero_add] at h2
      rw [h1, h2, ← Finset.mul_sum]; simp [S]
    simp_rw [hreidx]
    exact sum_units_sq_char_four hF hχ₄ hχ₄_sq (fun c ↦ (S c : NumberField.RingOfIntegers K))
  have hJ1 : ∑ c : F, χ₄ c * (S c : NumberField.RingOfIntegers K) = jacobiSum χ₄ χc ^ 2 := by
    have hexp : ∑ c : F, χ₄ c * (S c : NumberField.RingOfIntegers K) =
        ∑ u : F, χc u * χc (u - 1) * ∑ c : F, χ₄ c * χc (u - c) := by
      simp_rw [show ∀ c : F, (S c : NumberField.RingOfIntegers K) =
          ∑ u : F, χc u * χc (u - 1) * χc (u - c) from fun c ↦ by simp [S, χc, map_mul],
        Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have hinner : ∀ u : F, χc u * χc (u - 1) * ∑ c : F, χ₄ c * χc (u - c) =
        χ₄ u * χc (1 - u) * jacobiSum χ₄ χc := fun u ↦ by
      by_cases hu : u = 0
      · subst hu; simp [χc, MulChar.map_zero]
      · have hsub : ∑ c : F, χ₄ c * χc (u - c) = χ₄ u * χc u * jacobiSum χ₄ χc := by
          rw [← Fintype.sum_equiv (Equiv.mulLeft₀ u hu)
            (fun t : F ↦ χ₄ (u * t) * χc (u - u * t))
            (fun c : F ↦ χ₄ c * χc (u - c)) fun _ ↦ rfl]
          simp_rw [show ∀ t : F, χ₄ (u * t) * χc (u - u * t) =
              χ₄ u * χc u * (χ₄ t * χc (1 - t)) from fun t ↦ by
            rw [show u - u * t = u * (1 - t) by ring, map_mul, map_mul]; ring,
            ← Finset.mul_sum, jacobiSum]
        have hsq_u : χc u * χc u = 1 := by
          simpa [χc, sq] using congrArg (Int.cast : ℤ → NumberField.RingOfIntegers K)
            (quadraticChar_sq_one hu)
        have hsym_u : χc (u - 1) = χc (1 - u) := by
          simpa [χc] using congrArg (Int.cast : ℤ → NumberField.RingOfIntegers K)
            (show quadraticChar F (u - 1) = quadraticChar F (1 - u) from by
              rw [show u - 1 = (-1 : F) * (1 - u) by ring, map_mul, hneg, one_mul])
        rw [hsub]
        calc χc u * χc (u - 1) * (χ₄ u * χc u * jacobiSum χ₄ χc)
            = (χc u * χc u) * (χ₄ u * χc (u - 1) * jacobiSum χ₄ χc) := by ring
          _ = χ₄ u * χc (1 - u) * jacobiSum χ₄ χc := by rw [hsq_u, one_mul, hsym_u]
    rw [hexp]; simp_rw [hinner, ← Finset.sum_mul, jacobiSum, sq]
  obtain ⟨τ, _, hσ⟩ := TauCeti.exists_gal_apply_eq_pow_three_of_four (K := K)
  let σ : NumberField.RingOfIntegers K →+* NumberField.RingOfIntegers K :=
    (MulSemiringAction.toRingEquiv Gal(K/ℚ) (NumberField.RingOfIntegers K) τ).toRingHom
  have hσ_inv : χ₄⁻¹ = χ₄.ringHomComp σ := MulChar.ext fun u ↦ by
    have h4u : (χ₄ u) ^ 4 = 1 := by rw [← MulChar.pow_apply_coe, hχ₄_pow4, MulChar.one_apply_coe]
    change χ₄⁻¹ u =
      (MulSemiringAction.toRingEquiv Gal(K/ℚ) (NumberField.RingOfIntegers K) τ) (χ₄ u)
    rw [hσ _ h4u, hχ₄_inv, MulChar.pow_apply_coe]
  have hJ2 : ∑ c : F, χ₄⁻¹ c * (S c : NumberField.RingOfIntegers K) =
      (σ (jacobiSum χ₄ χc)) ^ 2 := by
    have hmap : ∑ c : F, χ₄⁻¹ c * (S c : NumberField.RingOfIntegers K) =
        σ (∑ c : F, χ₄ c * (S c : NumberField.RingOfIntegers K)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun c _ ↦ by
        rw [map_mul, map_intCast, hσ_inv, MulChar.ringHomComp_apply]
    rw [hmap, hJ1, map_pow]
  let α : NumberField.RingOfIntegers K := -χ₄ (-1) * jacobiSum χ₄ χ₄
  have hα_prim : TauCeti.IsPrimaryGaussian α :=
    TauCeti.isPrimaryGaussian_neg_apply_neg_one_mul_jacobiSum hχ₄_pow4 (by omega)
  have hχneg : (-χ₄ (-1)) ^ 2 = 1 := by
    rw [neg_sq, ← MulChar.pow_apply' χ₄ two_ne_zero, hχ₄_sq]; simp [χc, hneg]
  have hα_norm : Algebra.norm ℤ α = Fintype.card F := by
    have hnorm1 : Algebra.norm ℤ (-χ₄ (-1)) = 1 := by
      rcases sq_eq_one_iff.mp hχneg with h | h
      · rw [h, map_one]
      · have hm1 : (-1 : NumberField.RingOfIntegers K) = (-1 : ℤ) + (0 : ℤ) * hζ.toInteger := by
          simp
        rw [h, hm1, hζ.norm_intCast_add_intCast_mul_toInteger_of_four (-1) 0]; norm_num
    rw [map_mul, hnorm1, one_mul, TauCeti.norm_jacobiSum_eq_card_of_orderOf_eq_four hχ₄]
  obtain ⟨x, y, hα_xy⟩ := hζ.exists_intCast_add_intCast_mul_toInteger_eq (by decide) α
  have hxy_prim := (hζ.isPrimaryGaussian_add_mul_iff (a := x) (b := y)).mp (hα_xy ▸ hα_prim)
  have hx_odd : Odd x := by simp only [Int.ModEq, Int.odd_iff] at hxy_prim ⊢; omega
  have hy_even : Even y := by simp only [Int.ModEq, Int.even_iff] at hxy_prim ⊢; omega
  have hx2y2 : x ^ 2 + y ^ 2 = (Fintype.card F : ℤ) := by
    have hn := hζ.norm_intCast_add_intCast_mul_toInteger_of_four x y
    rw [hα_xy, hα_norm] at hn; exact hn.symm
  have hJ_sq : jacobiSum χ₄ χc ^ 2 = α ^ 2 := by
    have hq2 : (quadraticChar F 2 : NumberField.RingOfIntegers K) ^ 2 = 1 := by
      simpa using congrArg (Int.cast : ℤ → NumberField.RingOfIntegers K) (quadraticChar_sq_one h2)
    rw [jacobiSum_four_quad_eq hF hχ₄ hχ₄_sq, mul_pow, hq2, one_mul]
    simp only [α, mul_pow, hχneg, one_mul]
  have hσ_zeta : σ hζ.toInteger = -hζ.toInteger := by
    have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
    change (MulSemiringAction.toRingEquiv Gal(K/ℚ) (NumberField.RingOfIntegers K) τ)
      hζ.toInteger = _
    rw [hσ _ hζ.toInteger_isPrimitiveRoot.pow_eq_one]; linear_combination hζ.toInteger * hsq
  have hσ_α : σ α = (x : NumberField.RingOfIntegers K) -
      (y : NumberField.RingOfIntegers K) * hζ.toInteger := by
    rw [← hα_xy, map_add, map_mul, map_intCast, map_intCast, hσ_zeta]; ring
  have hsum_cast : (∑ x : Fˣ, ∑ y : Fˣ,
        (quadraticChar F (x * y * (x - y) * (x * y - 1)) : NumberField.RingOfIntegers K)) =
      ((2 * (Fintype.card F : ℤ) - 4 * y ^ 2 : ℤ) : NumberField.RingOfIntegers K) := by
    rw [hW4_cast]; simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hJ1, hJ2, hJ_sq, ← map_pow σ, hJ_sq, map_pow, hσ_α, ← hα_xy]
    have hsq := hζ.toInteger_isPrimitiveRoot.sq_eq_neg_one
    have hcast : (x : NumberField.RingOfIntegers K) ^ 2 + (y : NumberField.RingOfIntegers K) ^ 2 =
        (Fintype.card F : NumberField.RingOfIntegers K) := by exact_mod_cast hx2y2
    push_cast
    linear_combination 2 * hcast + (2 * (y : NumberField.RingOfIntegers K) ^ 2) * hsq
  refine ⟨x, y, hx_odd, hy_even, hx2y2, Int.cast_injective (α := NumberField.RingOfIntegers K) ?_⟩
  simpa using hsum_cast

private lemma eval_W4_in_cyclotomic (hF : Fintype.card F % 4 = 1) :
    ∃ x y : ℤ, Odd x ∧ Even y ∧ x ^ 2 + y ^ 2 = (Fintype.card F : ℤ) ∧
      ∑ x : Fˣ, ∑ y : Fˣ, quadraticChar F (x * y * (x - y) * (x * y - 1)) =
        2 * (Fintype.card F : ℤ) - 4 * y ^ 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have : NumberField (CyclotomicField 4 ℚ) := IsCyclotomicExtension.numberField {4} ℚ _
  exact eval_W4_in_cyclotomic_aux (CyclotomicField 4 ℚ) hF

/-- **Evans–Pulham–Sheehan (1981) 4-clique existence formula**: for any finite field `F` with
`|F| ≡ 1 (mod 4)`, there exist integers `x, y` with `Odd x`, `Even y`, `x² + y² = |F|`, and
`1536 * #(G.cliqueFinset 4) = |F| * (|F| - 1) * ((|F| - 9)² - 4y²)`. -/
theorem card_cliqueFinset_four_paleyGraph_exists (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] :
    ∃ x y : ℤ, Odd x ∧ Even y ∧ x ^ 2 + y ^ 2 = (Fintype.card F : ℤ) ∧
      1536 * (#((paleyGraph F hF).cliqueFinset 4) : ℤ) =
        (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
          (((Fintype.card F : ℤ) - 9) ^ 2 - 4 * y ^ 2) := by
  obtain ⟨x, y, hx, hy, hsq, hW4⟩ := eval_W4_in_cyclotomic hF
  have hW : paleyDoubleWeightSum F = 4 * (Fintype.card F : ℤ) - 4 * y ^ 2 + 4 := by
    rw [paleyDoubleWeightSum_expand hF, hW4]; ring
  have hO32 : (32 : ℤ) * #((((paleyGraph F hF).commonNeighbors 0 1).toFinset ×ˢ
        ((paleyGraph F hF).commonNeighbors 0 1).toFinset).filter
          fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) =
      ((Fintype.card F : ℤ) - 9) ^ 2 - 4 * y ^ 2 := by
    rw [thirtyTwo_mul_O01_eq_doubleWeightSum hF, hW]; ring
  have h48 : (48 * (#((paleyGraph F hF).cliqueFinset 4) : ℤ)) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
        (#((((paleyGraph F hF).commonNeighbors 0 1).toFinset ×ˢ
          ((paleyGraph F hF).commonNeighbors 0 1).toFinset).filter
            fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2) : ℤ) := by
    have hnat := fortyEight_mul_card_cliqueFinset_four_paleyGraph hF
    zify [Fintype.card_pos (α := F)] at hnat; exact hnat
  refine ⟨x, y, hx, hy, hsq, ?_⟩
  calc 1536 * (#((paleyGraph F hF).cliqueFinset 4) : ℤ) =
        32 * (48 * (#((paleyGraph F hF).cliqueFinset 4) : ℤ)) := by ring
    _ = (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
          ((32 : ℤ) * #((((paleyGraph F hF).commonNeighbors 0 1).toFinset ×ˢ
            ((paleyGraph F hF).commonNeighbors 0 1).toFinset).filter
              fun p : F × F ↦ (paleyGraph F hF).Adj p.1 p.2)) := by rw [h48]; ring
    _ = (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
          (((Fintype.card F : ℤ) - 9) ^ 2 - 4 * y ^ 2) := by rw [hO32]

/-- **Evans–Pulham–Sheehan 4-clique formula for prime fields**: when `|F|` is prime and
`|F| ≡ 1 (mod 4)`, the formula holds for *every* integer decomposition `x² + y² = |F|` with
`Even y`. -/
theorem card_cliqueFinset_four_paleyGraph_of_prime (hF : Fintype.card F % 4 = 1)
    [DecidableRel (paleyGraph F hF).Adj] (hp : Nat.Prime (Fintype.card F)) {x y : ℤ}
    (hy : Even y) (hsq : x ^ 2 + y ^ 2 = (Fintype.card F : ℤ)) :
    1536 * (#((paleyGraph F hF).cliqueFinset 4) : ℤ) =
      (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
        (((Fintype.card F : ℤ) - 9) ^ 2 - 4 * y ^ 2) := by
  obtain ⟨_, y₀, _, hy₀, hsq₀, hform⟩ := card_cliqueFinset_four_paleyGraph_exists hF
  rwa [hp.sq_eq_sq_of_sq_add_sq hF hy₀ hy hsq₀ hsq] at hform

/-- **Evans–Pulham–Sheehan 4-clique formula on `ZMod p`** using `Nat.paleySumSqY p`. -/
theorem card_cliqueFinset_four_paleyGraph_zmod (p : ℕ) [hp : Fact p.Prime] (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph (ZMod p) (by simpa only [ZMod.card] using hp4)).Adj] :
    1536 * (#((paleyGraph (ZMod p) (by simpa only [ZMod.card] using hp4)).cliqueFinset 4) : ℤ) =
      (p : ℤ) * ((p : ℤ) - 1) * (((p : ℤ) - 9) ^ 2 - 4 * (p.paleySumSqY : ℤ) ^ 2) := by
  obtain ⟨x, _, _, hsq⟩ := Nat.paleySumSqY_sq_add hp.out hp4
  have he : Even (p.paleySumSqY : ℤ) := by
    obtain ⟨k, hk⟩ := Nat.paleySumSqY_even p; exact ⟨k, by rw [hk]; push_cast; ring⟩
  have hF' : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hp' : Nat.Prime (Fintype.card (ZMod p)) := by rw [ZMod.card]; exact hp.out
  have hsq' : (x : ℤ) ^ 2 + (p.paleySumSqY : ℤ) ^ 2 = (Fintype.card (ZMod p) : ℤ) := by
    rw [ZMod.card]; exact_mod_cast hsq
  have hform := card_cliqueFinset_four_paleyGraph_of_prime (F := ZMod p) hF' hp' he hsq'
  simpa only [ZMod.card] using hform

/-- **Evans–Pulham–Sheehan 4-clique formula on `ZMod p`** for any `x² + y² = p` with `Even y`. -/
theorem card_cliqueFinset_four_paleyGraph_zmod_of_sq_add_sq (p : ℕ) [hp : Fact p.Prime]
    (hp4 : p % 4 = 1)
    [DecidableRel (paleyGraph (ZMod p) (by simpa only [ZMod.card] using hp4)).Adj]
    {x y : ℤ} (hy : Even y) (hsq : x ^ 2 + y ^ 2 = (p : ℤ)) :
    1536 * (#((paleyGraph (ZMod p) (by simpa only [ZMod.card] using hp4)).cliqueFinset 4) : ℤ) =
      (p : ℤ) * ((p : ℤ) - 1) * (((p : ℤ) - 9) ^ 2 - 4 * y ^ 2) := by
  have hF' : Fintype.card (ZMod p) % 4 = 1 := by rw [ZMod.card]; exact hp4
  have hp' : Nat.Prime (Fintype.card (ZMod p)) := by rw [ZMod.card]; exact hp.out
  have hsq' : x ^ 2 + y ^ 2 = (Fintype.card (ZMod p) : ℤ) := by rw [ZMod.card]; exact hsq
  have hform := card_cliqueFinset_four_paleyGraph_of_prime (F := ZMod p) hF' hp' hy hsq'
  simpa only [ZMod.card] using hform

end EvansPulhamSheehan

/-! ### 4. Concrete `[Nontrivial]` and `q = 25` Sharpness Witnesses -/

section Witnesses

/-- The Paley graph on `ZMod 5` contains no `4`-cliques. -/
theorem card_cliqueFinset_four_paleyGraph_zmod_five
    (h5 : Fintype.card (ZMod 5) % 4 = 1) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∀ [DecidableRel (paleyGraph (ZMod 5) h5).Adj],
      #((paleyGraph (ZMod 5) h5).cliqueFinset 4) = 0 := by
  intro _ inst
  have h := @card_cliqueFinset_four_paleyGraph_of_prime (ZMod 5) _ _ _ h5 inst
    (by rw [ZMod.card]; exact Nat.prime_five) 1 2 (by decide) (by rw [ZMod.card]; norm_num)
  rw [ZMod.card] at h; omega

/-- The Paley graph on `ZMod 13` contains no `4`-cliques. -/
theorem card_cliqueFinset_four_paleyGraph_zmod_thirteen
    (h13 : Fintype.card (ZMod 13) % 4 = 1) :
    have : Fact (Nat.Prime 13) := ⟨by decide⟩
    ∀ [DecidableRel (paleyGraph (ZMod 13) h13).Adj],
      #((paleyGraph (ZMod 13) h13).cliqueFinset 4) = 0 := by
  intro _ inst
  have h := @card_cliqueFinset_four_paleyGraph_of_prime (ZMod 13) _ _ _ h13 inst
    (by rw [ZMod.card]; decide) 3 2 (by decide) (by rw [ZMod.card]; norm_num)
  rw [ZMod.card] at h; omega

/-- The Paley graph on `ZMod 17` contains no `4`-cliques (`17 = 1² + 4²`). -/
theorem card_cliqueFinset_four_paleyGraph_zmod_seventeen
    (h17 : Fintype.card (ZMod 17) % 4 = 1) :
    have : Fact (Nat.Prime 17) := ⟨by decide⟩
    ∀ [DecidableRel (paleyGraph (ZMod 17) h17).Adj],
      #((paleyGraph (ZMod 17) h17).cliqueFinset 4) = 0 := by
  intro _ inst
  have h := @card_cliqueFinset_four_paleyGraph_of_prime (ZMod 17) _ _ _ h17 inst
    (by rw [ZMod.card]; decide) 1 4 (by decide) (by rw [ZMod.card]; norm_num)
  rw [ZMod.card] at h; omega

private lemma isSquare_of_card_twentyFive_iff {F : Type*} [Field F] [Fintype F]
    (h25 : Fintype.card F = 25) {a : F} (ha : a ≠ 0) :
    IsSquare a ↔ (a ^ 6) ^ 2 = 1 := by
  have hodd : ringChar F ≠ 2 := ringChar_ne_two_of_card_mod_four_eq_one (by rw [h25])
  rw [FiniteField.isSquare_iff hodd ha, h25, show 25 / 2 = 6 * 2 by rfl, pow_mul]

/-- Exact `4`-clique count for every finite field of cardinality `25`:
`#((paleyGraph F hF).cliqueFinset 4) = 75`. -/
theorem card_cliqueFinset_four_paleyGraph_of_card_eq_twentyFive {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (h25 : Fintype.card F = 25)
    [DecidableRel (paleyGraph F (by rw [h25])).Adj] :
    #((paleyGraph F (by rw [h25])).cliqueFinset 4) = 75 := by
  have hF : Fintype.card F % 4 = 1 := by rw [h25]
  let S := ((paleyGraph F hF).commonNeighbors 0 1).toFinset
  have hchar : ringChar F = 5 := by
    obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F); rw [h25] at hcard
    have hdvd : ringChar F ∣ 5 ^ 2 := by
      have h25dvd : ringChar F ∣ 25 := by rw [hcard]; exact dvd_pow_self _ (PNat.ne_zero n)
      norm_num at h25dvd ⊢; exact h25dvd
    exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd _
      (hp.dvd_of_dvd_pow hdvd)).resolve_left hp.ne_one
  have hchar5 : (5 : F) = 0 := by simpa [hchar] using (ringChar.Nat.cast_ringChar (R := F))
  have hne2 : (2 : F) ≠ 0 := Ring.two_ne_zero (by rw [hchar]; decide)
  have hne3 : (3 : F) ≠ 0 := fun h ↦ hne2 (by linear_combination -h + hchar5)
  have hne4 : (4 : F) ≠ 0 := fun h ↦ one_ne_zero (by linear_combination -h + hchar5)
  have hneg : IsSquare (-1 : F) := isSquare_neg_one_iff.mpr (by omega)
  have h2sq : IsSquare (2 : F) := (isSquare_of_card_twentyFive_iff h25 hne2).mpr (by
    have h24 : (2 : F) ^ 4 = 1 := by linear_combination 3 * hchar5
    calc ((2 : F) ^ 6) ^ 2 = ((2 : F) ^ 4) ^ 3 := by ring
      _ = 1 := by rw [h24, one_pow])
  have h3sq : IsSquare (3 : F) := (isSquare_of_card_twentyFive_iff h25 hne3).mpr (by
    have h34 : (3 : F) ^ 4 = 1 := by linear_combination 16 * hchar5
    calc ((3 : F) ^ 6) ^ 2 = ((3 : F) ^ 4) ^ 3 := by ring
      _ = 1 := by rw [h34, one_pow])
  let S₀ : Finset F := {2, 3, 4}
  have hS₀_sub : S₀ ⊆ S := fun z hz ↦ by
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, paleyGraph_adj_iff, paleyGraph_adj_iff]
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨⟨hne2.symm, by rw [zero_sub]; simpa only [neg_one_mul] using hneg.mul h2sq⟩,
        ⟨fun h ↦ one_ne_zero (by linear_combination -h),
          by rw [show (1 : F) - 2 = -1 by ring]; exact hneg⟩⟩
    · exact ⟨⟨hne3.symm, by rw [zero_sub]; simpa only [neg_one_mul] using hneg.mul h3sq⟩,
        ⟨fun h ↦ hne2 (by linear_combination -h),
          by rw [show (1 : F) - 3 = -2 by ring]; simpa only [neg_mul, one_mul] using hneg.mul h2sq⟩⟩
    · exact ⟨⟨hne4.symm, by
          rw [zero_sub, show -(4 : F) = 1 by linear_combination -hchar5]; exact IsSquare.one⟩,
        ⟨fun h ↦ hne3 (by linear_combination -h),
          by rw [show (1 : F) - 4 = -3 by ring]; simpa only [neg_mul, one_mul] using hneg.mul h3sq⟩⟩
  have hS_card : #S = 5 := by
    rw [Set.toFinset_card, (isSRGWith_paleyGraph hF).of_adj 0 1 (paleyGraph_adj_zero_one hF), h25]
  have hS₀_card : #S₀ = 3 := by
    have h23 : (2 : F) ≠ 3 := fun h ↦ one_ne_zero (by linear_combination -h)
    have h24 : (2 : F) ≠ 4 := fun h ↦ hne2 (by linear_combination -h)
    have h34 : (3 : F) ≠ 4 := fun h ↦ one_ne_zero (by linear_combination -h)
    rw [Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
  obtain ⟨v, hv_diff⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hS₀_sub, hS_card, hS₀_card]; omega)
  have hvS : v ∈ S := (Finset.mem_sdiff.mp hv_diff).1
  have hvS₀ : v ∉ S₀ := (Finset.mem_sdiff.mp hv_diff).2
  have hv_adj := (SimpleGraph.mem_commonNeighbors _).mp (Set.mem_toFinset.mp hvS)
  have hv0 : v ≠ 0 := hv_adj.1.ne.symm; have hv1 : v ≠ 1 := hv_adj.2.ne.symm
  have hv2 : v ≠ 2 := fun h ↦ hvS₀ (by simp [S₀, h])
  have hv3 : v ≠ 3 := fun h ↦ hvS₀ (by simp [S₀, h])
  have hv4 : v ≠ 4 := fun h ↦ hvS₀ (by simp [S₀, h])
  have hv_sq : IsSquare v := by
    rw [show v = (-1 : F) * (0 - v) by ring]
    exact hneg.mul ((paleyGraph_adj_iff hF).mp hv_adj.1).2
  have hv1_sq : IsSquare (v - 1) := by
    simpa only [neg_one_mul, neg_sub] using hneg.mul ((paleyGraph_adj_iff hF).mp hv_adj.2).2
  have hv_frob_ne : v ^ 5 ≠ v := fun h ↦ by
    have hpoly : v ^ 5 - v = v * (v - 1) * (v - 2) * (v - 3) * (v - 4) := by
      linear_combination (2 * v ^ 4 - 7 * v ^ 3 + 10 * v ^ 2 - 5 * v) * hchar5
    have hprod : v * (v - 1) * (v - 2) * (v - 3) * (v - 4) = 0 := by rw [← hpoly, sub_eq_zero.mpr h]
    simp only [mul_eq_zero, sub_eq_zero] at hprod
    rcases hprod with ((((h0 | h1) | h2) | h3) | h4) <;> contradiction
  have hpow25 : ∀ a : F, (a ^ 5) ^ 5 = a := fun a ↦ by
    rw [← pow_mul, show 5 * 5 = 25 by rfl, ← h25, FiniteField.pow_card]
  have hfrob_sub : ∀ a b : F, (a - b) ^ 5 = a ^ 5 - b ^ 5 := fun a b ↦ by
    linear_combination (-a ^ 4 * b + 2 * a ^ 3 * b ^ 2 - 2 * a ^ 2 * b ^ 3 + a * b ^ 4) * hchar5
  have ha5 : ∀ a ∈ S₀, a ^ 5 = a := fun a ha ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · linear_combination 6 * hchar5
    · linear_combination 48 * hchar5
    · linear_combination 204 * hchar5
  have hv5S₀ : v ^ 5 ∉ S₀ := fun hmem ↦
    hv_frob_ne (((hpow25 v).symm.trans (ha5 (v ^ 5) hmem)).symm)
  have hv5S : v ^ 5 ∈ S := by
    rw [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, paleyGraph_adj_iff, paleyGraph_adj_iff]
    obtain ⟨r, hr⟩ := hv_sq; obtain ⟨s, hs⟩ := hv1_sq
    have hr5 : IsSquare (v ^ 5) := ⟨r ^ 5, by rw [hr]; ring⟩
    have hs5 : IsSquare (v ^ 5 - 1) := by
      rw [show (1 : F) = 1 ^ 5 by ring, ← hfrob_sub, hs]; exact ⟨s ^ 5, by ring⟩
    refine ⟨⟨(pow_ne_zero 5 hv0).symm,
      by rw [zero_sub]; simpa only [neg_one_mul] using hneg.mul hr5⟩,
      ⟨fun h ↦ pow_ne_zero 5 (sub_ne_zero.mpr hv1) (by
        rw [hfrob_sub, one_pow]; linear_combination -h),
      by rw [show (1 : F) - v ^ 5 = (-1 : F) * (v ^ 5 - 1) by ring]; exact hneg.mul hs5⟩⟩
  have hv_min : v ^ 2 - v + 1 = 0 ∧ v ^ 6 = 1 := by
    have hv6_sq : (v ^ 6) ^ 2 = 1 := (isSquare_of_card_twentyFive_iff h25 hv0).mp hv_sq
    have hv1_6_sq : ((v - 1) ^ 6) ^ 2 = 1 :=
      (isSquare_of_card_twentyFive_iff h25 (sub_ne_zero.mpr hv1)).mp hv1_sq
    have h6_rel : (v - 1) ^ 6 = v ^ 6 - (v ^ 5 + v) + 1 := by
      calc (v - 1) ^ 6 = (v - 1) ^ 5 * (v - 1) := by ring
        _ = (v ^ 5 - 1) * (v - 1) := by rw [hfrob_sub, one_pow]
        _ = v ^ 6 - (v ^ 5 + v) + 1 := by ring
    rcases sq_eq_one_iff.mp hv6_sq with h1 | h1 <;>
      rcases sq_eq_one_iff.mp hv1_6_sq with h2 | h2 <;> rw [h1, h2] at h6_rel
    · have htr : v ^ 5 + v = 1 := by linear_combination h6_rel
      exact ⟨by linear_combination v * htr - h1, h1⟩
    · exfalso; have htr : v ^ 5 + v = 3 := by linear_combination h6_rel
      exact hv4 (sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by linear_combination v * htr - h1 + (-v + 3) * hchar5)))
    · exfalso; have htr : v ^ 5 + v = -1 := by linear_combination h6_rel
      exact hv2 (sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by linear_combination v * htr - h1 + (-v + 1) * hchar5)))
    · exfalso; have htr : v ^ 5 + v = 1 := by linear_combination h6_rel
      exact hv3 (sub_eq_zero.mp (sq_eq_zero_iff.mp
        (by linear_combination v * htr - h1 + (-v + 2) * hchar5)))
  have hv_tr : v ^ 5 + v = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hv_min.1 + hv_min.2 :
      v * (v ^ 5 + v - 1) = 0)).resolve_left hv0)
  have hS_eq : S = insert v (insert (v ^ 5) S₀) := (Finset.eq_of_subset_of_card_le
    (fun z hz ↦ by
      simp only [Finset.mem_insert] at hz
      rcases hz with rfl | rfl | hz₀ <;> first | exact hvS | exact hv5S | exact hS₀_sub hz₀)
    (by
      rw [Finset.card_insert_of_notMem (fun hmem ↦ by
          rcases Finset.mem_insert.mp hmem with h | h
          · exact hv_frob_ne h.symm
          · exact hvS₀ h), Finset.card_insert_of_notMem hv5S₀, hS₀_card, hS_card])).symm
  have h4_ne_1 : (4 : F) ≠ 1 := fun h ↦ hne3 (by linear_combination h)
  have hnot_adj_v_a : ∀ a ∈ S₀, ¬ (paleyGraph F hF).Adj v a := fun a ha hadj ↦ by
    have hvsq : ((v - a) ^ 6) ^ 2 = 1 := (isSquare_of_card_twentyFive_iff h25
      (sub_ne_zero.mpr hadj.ne)).mp ((paleyGraph_adj_iff hF).mp hadj).2
    have h6val : (v - a) ^ 6 = 1 - a + a ^ 2 := by
      calc (v - a) ^ 6 = (v ^ 5 - a ^ 5) * (v - a) := by rw [← hfrob_sub]; ring
        _ = v ^ 6 - a * (v ^ 5 + v) + a ^ 2 + (a - a ^ 5) * (v - a) := by ring
        _ = 1 - a + a ^ 2 := by rw [hv_min.2, hv_tr, ha5 a ha, sub_self, zero_mul, add_zero]; ring
    rw [h6val] at hvsq; simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact h4_ne_1 (by linear_combination hvsq - 1 * hchar5)
    · exact h4_ne_1 (by linear_combination hvsq - 9 * hchar5)
    · exact h4_ne_1 (by linear_combination hvsq - 33 * hchar5)
  have hnot_adj_v_v5 : ¬ (paleyGraph F hF).Adj v (v ^ 5) := fun hadj ↦ by
    have hvsq : ((v - v ^ 5) ^ 6) ^ 2 = 1 := (isSquare_of_card_twentyFive_iff h25
      (sub_ne_zero.mpr hv_frob_ne.symm)).mp ((paleyGraph_adj_iff hF).mp hadj).2
    have hsq2 : (v - v ^ 5) ^ 2 = -3 := by
      have hid : (v - v ^ 5) ^ 2 = (v ^ 5 + v) ^ 2 - 4 * v ^ 6 := by ring
      rw [hid, hv_tr, hv_min.2]; ring
    have h6sq : ((v - v ^ 5) ^ 6) ^ 2 = 4 := by
      rw [show 6 = 2 * 3 by rfl, pow_mul, hsq2]; linear_combination 145 * hchar5
    exact h4_ne_1 (h6sq.symm.trans hvsq)
  have hnot_adj_v5_a : ∀ a ∈ S₀, ¬ (paleyGraph F hF).Adj (v ^ 5) a := fun a ha hadj ↦ by
    have hpow5_sq : IsSquare ((v - a) ^ 5) := by
      rw [hfrob_sub, ha5 a ha]; exact ((paleyGraph_adj_iff hF).mp hadj).2
    have hv_a_sq : IsSquare (v - a) := by
      obtain ⟨r, hr⟩ := hpow5_sq; rw [← hpow25 (v - a)]
      exact ⟨r ^ 5, by rw [← pow_mul, mul_comm 5 5, pow_mul, hr]; ring⟩
    exact hnot_adj_v_a a ha ((paleyGraph_adj_iff hF).mpr ⟨fun h ↦ hvS₀ (h ▸ ha), hv_a_sq⟩)
  have hP2_sub : ((paleyGraph F hF).cliqueFinset 2 |>.filter fun p ↦ p ⊆ S) ⊆
      S₀.powersetCard 2 := by
    intro p hp
    obtain ⟨⟨hp_cl, hp_card⟩, hp_sub⟩ := by
      simpa only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff]
        using hp
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hp_card⟩
    obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (by omega : 1 < #p) x
    have hxS := hp_sub hx; have hyS := hp_sub hy; have hadj := hp_cl hx hy hxy.symm
    rw [hS_eq, Finset.mem_insert, Finset.mem_insert] at hxS hyS
    rcases hxS with rfl | rfl | hx₀
    · rcases hyS with rfl | rfl | hy₀
      · exact (hxy rfl).elim
      · exact (hnot_adj_v_v5 hadj).elim
      · exact (hnot_adj_v_a y hy₀ hadj).elim
    · rcases hyS with rfl | rfl | hy₀
      · exact (hnot_adj_v_v5 hadj.symm).elim
      · exact (hxy rfl).elim
      · exact (hnot_adj_v5_a y hy₀ hadj).elim
    · exact hx₀
  have hP2_le : #(((paleyGraph F hF).cliqueFinset 2).filter fun p ↦ p ⊆ S) ≤ 3 := by
    have hle := Finset.card_le_card hP2_sub
    rw [Finset.card_powersetCard, hS₀_card] at hle; norm_num at hle; exact hle
  obtain ⟨x, y, _, hy_even, hxy_sq, hform⟩ := card_cliqueFinset_four_paleyGraph_exists hF
  have hy_bound : y ^ 2 ≤ 25 := by
    nlinarith [sq_nonneg x, show (Fintype.card F : ℤ) = 25 by exact_mod_cast h25]
  obtain ⟨k, hk⟩ := hy_even; rw [hk] at hy_bound
  have hk_cases : k = 0 ∨ k ^ 2 = 1 ∨ k ^ 2 = 4 := by
    have hk1 : -2 ≤ k := by nlinarith
    have hk2 : k ≤ 2 := by nlinarith
    interval_cases k <;> decide
  have h24 := twentyFour_mul_card_cliqueFinset_four_paleyGraph hF
  dsimp only [S] at hP2_le; rw [h25] at h24 hform hxy_sq
  rcases hk_cases with rfl | hk1 | hk4
  · rw [hk, zero_add] at hform
    have h100 : #((paleyGraph F hF).cliqueFinset 4) = 100 := by omega
    rw [h100] at h24; omega
  · exfalso
    have hy2 : y ^ 2 = 4 := by
      have : y ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
      linarith
    have hx2 : x ^ 2 = 21 := by linear_combination hxy_sq - hy2
    rcases le_or_gt |x| 4 with h | h <;> nlinarith [sq_abs x, abs_nonneg x]
  · have hy2 : y ^ 2 = 16 := by
      have : y ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
      linarith
    rw [hy2] at hform; omega

/-- Sharpness at `|F| = 25`: the trivial decomposition `5² + 0² = 25` (`Even 0`) fails the
prime-field Evans–Pulham–Sheehan formula (`1536 * 75 = 115200 ≠ 153600`). -/
theorem not_card_cliqueFinset_four_paleyGraph_formula_at_twentyFive {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (h25 : Fintype.card F = 25)
    [DecidableRel (paleyGraph F (by rw [h25])).Adj] :
    (5 : ℤ) ^ 2 + (0 : ℤ) ^ 2 = (Fintype.card F : ℤ) ∧ Even (0 : ℤ) ∧
      1536 * (#((paleyGraph F (by rw [h25])).cliqueFinset 4) : ℤ) ≠
        (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
          (((Fintype.card F : ℤ) - 9) ^ 2 - 4 * (0 : ℤ) ^ 2) := by
  have h75 := card_cliqueFinset_four_paleyGraph_of_card_eq_twentyFive h25
  rw [h25, h75]; exact ⟨by norm_num, Even.zero, by norm_num⟩

/-- Non-vacuity witness for `|F| = 25` sharpness via `GaloisField 5 2`. -/
theorem exists_field_card_twentyFive_sharpness :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (hF : Fintype.card F % 4 = 1) (_ : DecidableRel (paleyGraph F hF).Adj),
      Fintype.card F = 25 ∧
        (5 : ℤ) ^ 2 + (0 : ℤ) ^ 2 = (Fintype.card F : ℤ) ∧ Even (0 : ℤ) ∧
        #((paleyGraph F hF).cliqueFinset 4) = 75 ∧
        1536 * (#((paleyGraph F hF).cliqueFinset 4) : ℤ) ≠
          (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) - 1) *
            (((Fintype.card F : ℤ) - 9) ^ 2 - 4 * (0 : ℤ) ^ 2) := by
  classical
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let F := GaloisField 5 2; have hFfin : Fintype F := Fintype.ofFinite F
  have h25 : Fintype.card F = 25 := by
    dsimp [F]; rw [← Nat.card_eq_fintype_card, GaloisField.card 5 2 (by decide)]; norm_num
  have hF : Fintype.card F % 4 = 1 := by rw [h25]
  refine ⟨F, inferInstance, hFfin, inferInstance, hF, inferInstance, h25,
    by rw [h25]; norm_num, Even.zero,
    card_cliqueFinset_four_paleyGraph_of_card_eq_twentyFive h25,
    (not_card_cliqueFinset_four_paleyGraph_formula_at_twentyFive h25).2.2⟩

end Witnesses

end FiniteField
