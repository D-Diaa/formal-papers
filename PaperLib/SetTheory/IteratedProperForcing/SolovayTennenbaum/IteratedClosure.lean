module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.IteratedFactor

/-!
# Small CCC Subposet Closure and Cardinal Bounds

Provides internal `ZFC` cardinality and subposet closure tools for the final Solovay–Tennenbaum
proof of `(2^{ℵ₀})^{M[G]} = κ` and `MA`:

1. `ZFClass.IsZFModel.exists_funcSpaceIn_postcomp_inj`: post-composition along an injection
   `ι : C ↪ D` injects `(C^A)^M` into `(D^A)^M`.
2. `ZFClass.IsZFModel.exists_prod_inj_cardinal`: for any ordinals `α, β ≤ μ` below an infinite
   `M`-cardinal `μ`, `α × β` injects inside `M` into `μ`.
3. `ZFClass.IsZFCModel.exists_small_ccc_subposet`: inside any transitive `ZFC`-model `N`, given an
   `N`-ccc poset `(Q, leQ, oneQ)` and a family `𝒟 ∈ N` of dense subsets of `N`-size `≤ λ`,
   constructs an `N`-cardinal `θ₀ ≤ max λ ω` (`∅ ∈ θ₀.toZFSet`), an order-isomorphic `N`-ccc
   subposet `(θ₀, le₀, ∅)` via `b : θ₀ ≃ Qs ⊆ Q` with `pair ∅ oneQ ∈ b`, and a code `Dcode ⊆ λ × θ₀`
   whose slices are dense in `(θ₀, le₀)` and map under `b` into the corresponding sets in `𝒟`.
-/

@[expose] public section

universe u

open Cardinal Order Ordinal

namespace ZFClass

section IteratedClosure

variable {M N : ZFClass.{u}}

/-! ### 1. Post-Composition and Product Injections -/

/-- Post-composition with an injection `ι : C ↪ D` in `M` yields an injection
`M.funcSpaceIn A C ↪ M.funcSpaceIn A D` in `M`. -/
theorem IsZFModel.exists_funcSpaceIn_postcomp_inj (hZF : M.IsZFModel)
    {A C D ι : ZFSet.{u}} (hAM : A ∈ M) (hCM : C ∈ M) (hDM : D ∈ M)
    (hιM : ι ∈ M) (hι : ZFSet.IsZFInjection C D ι) :
    ∃ e ∈ M, ZFSet.IsZFInjection (M.funcSpaceIn A C) (M.funcSpaceIn A D) e := by
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  let FAC := M.funcSpaceIn A C
  let FAD := M.funcSpaceIn A D
  have hFACM : FAC ∈ M := hZF.funcSpaceIn_mem hAM hCM
  have hFADM : FAD ∈ M := hZF.funcSpaceIn_mem hAM hDM
  let e : ZFSet.{u} := (FAC.prod FAD).sep fun z ↦
    ∃ g h : M, z = ZFSet.pair g.1 h.1 ∧
      ∀ a d : M, ZFSet.pair a.1 d.1 ∈ h.1 ↔
        ∃ c : M, ZFSet.pair a.1 c.1 ∈ g.1 ∧ ZFSet.pair c.1 d.1 ∈ ι
  have heM : e ∈ M := by
    -- Under ∃ g h: 0:h, 1:g, 2:z
    -- Under ∀ a d: 0:d, 1:a, 2:h, 3:g, 4:z
    -- Under ∃ c:   0:c, 1:d, 2:a, 3:h, 4:g, 5:z
    have hDef : M.StDef 1 (fun xs ↦ ∃ g h : M, (xs 0).1 = ZFSet.pair g.1 h.1 ∧
        ∀ a d : M, ZFSet.pair a.1 d.1 ∈ h.1 ↔
          ∃ c : M, ZFSet.pair a.1 c.1 ∈ g.1 ∧ ZFSet.pair c.1 d.1 ∈ ι) :=
      (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        StDef.all <| StDef.all <|
          ((isDef_pairMem htr).relabel ![1, 0, 2]).iff <|
            StDef.ex <| ((isDef_pairMem htr).relabel ![2, 0, 4]).and <|
              stDef_pairMem_const htr ⟨ι, hιM⟩ 0 1).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hFACM hFADM)
  refine ⟨e, heM, ⟨ZFSet.sep_subset, fun g hg ↦ ?_⟩,
    fun g₁ hg₁ g₂ hg₂ h h1 h2 ↦ ?_⟩
  · obtain ⟨hgM, hgf⟩ := mem_funcSpaceIn_iff.mp hg
    let hval := ZFSet.funcComp A D g ι
    have hhM : hval ∈ M := hZF.funcComp_mem hAM hCM hDM hgM hιM hgf.1
    have hhF : ZFSet.IsFunc A D hval := ZFSet.isFunc_funcComp hgf hι.1
    have hhFAD : hval ∈ FAD := mem_funcSpaceIn_iff.mpr ⟨hhM, hhF⟩
    refine ⟨hval, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hg, hhFAD⟩,
        ⟨g, hgM⟩, ⟨hval, hhM⟩, rfl, fun a d ↦ ?_⟩, fun h' hh' ↦ ?_⟩
    · rw [ZFSet.pair_mem_funcComp_iff]
      refine ⟨fun ⟨_, _, c, hac, hcd⟩ ↦
          ⟨⟨c, pair_right_mem htr (htr.mem_of_mem hgM hac)⟩, hac, hcd⟩,
        fun ⟨c, hac, hcd⟩ ↦ ⟨(ZFSet.pair_mem_prod.mp (hgf.1 hac)).1,
          (ZFSet.pair_mem_prod.mp (hι.1.1 hcd)).2, c.1, hac, hcd⟩⟩
    · obtain ⟨hprod, g', h'', hEq, hall⟩ := ZFSet.mem_sep.mp hh'
      obtain ⟨hgEq, hhEq⟩ := ZFSet.pair_injective hEq
      have hh'F := (mem_funcSpaceIn_iff.mp (ZFSet.pair_mem_prod.mp hprod).2).2
      refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · obtain ⟨a, ha, d, hd, rfl⟩ := ZFSet.mem_prod.mp (hh'F.1 hz)
        obtain ⟨c, hac, hcd⟩ := (hall ⟨a, htr.mem_of_mem hAM ha⟩
          ⟨d, htr.mem_of_mem hDM hd⟩).mp (hhEq ▸ hz)
        exact ZFSet.pair_mem_funcComp_iff.mpr ⟨ha, hd, c.1, hgEq ▸ hac, hcd⟩
      · obtain ⟨a, ha, d, hd, rfl⟩ := ZFSet.mem_prod.mp (hhF.1 hz)
        obtain ⟨_, _, c, hac, hcd⟩ := ZFSet.pair_mem_funcComp_iff.mp hz
        exact hhEq.symm ▸ (hall ⟨a, htr.mem_of_mem hAM ha⟩ ⟨d, htr.mem_of_mem hDM hd⟩).mpr
          ⟨⟨c, pair_right_mem htr (htr.mem_of_mem hgM hac)⟩, hgEq.symm ▸ hac, hcd⟩
  · obtain ⟨_, g₁', h₁', hEq1, hall1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, g₂', h₂', hEq2, hall2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨hg1Eq, hh1Eq⟩ := ZFSet.pair_injective hEq1
    obtain ⟨hg2Eq, hh2Eq⟩ := ZFSet.pair_injective hEq2
    obtain ⟨hg1M, hg1F⟩ := mem_funcSpaceIn_iff.mp hg₁
    obtain ⟨hg2M, hg2F⟩ := mem_funcSpaceIn_iff.mp hg₂
    have hsub : ∀ {u v : ZFSet.{u}} (huM : u ∈ M) (huF : ZFSet.IsFunc A C u)
        (hvF : ZFSet.IsFunc A C v),
        (∀ a d : M, ZFSet.pair a.1 d.1 ∈ h ↔
          ∃ c : M, ZFSet.pair a.1 c.1 ∈ u ∧ ZFSet.pair c.1 d.1 ∈ ι) →
        (∀ a d : M, ZFSet.pair a.1 d.1 ∈ h ↔
          ∃ c : M, ZFSet.pair a.1 c.1 ∈ v ∧ ZFSet.pair c.1 d.1 ∈ ι) →
        u ⊆ v := fun huM huF hvF hs1 hs2 z hz ↦ by
      obtain ⟨a, ha, c, hc, rfl⟩ := ZFSet.mem_prod.mp (huF.1 hz)
      obtain ⟨d, hcd, _⟩ := hι.1.2 c hc
      have hdD := (ZFSet.pair_mem_prod.mp (hι.1.1 hcd)).2
      have had : ZFSet.pair a d ∈ h :=
        (hs1 ⟨a, htr.mem_of_mem hAM ha⟩ ⟨d, htr.mem_of_mem hDM hdD⟩).mpr
          ⟨⟨c, htr.mem_of_mem hCM hc⟩, hz, hcd⟩
      obtain ⟨c', hac', hc'd⟩ :=
        (hs2 ⟨a, htr.mem_of_mem hAM ha⟩ ⟨d, htr.mem_of_mem hDM hdD⟩).mp had
      have hc'C := (ZFSet.pair_mem_prod.mp (hvF.1 hac')).2
      have hcEq : c'.1 = c := hι.2 c'.1 hc'C c hc d hc'd hcd
      rwa [← hcEq]
    have hs1 : ∀ a d : M, ZFSet.pair a.1 d.1 ∈ h ↔
        ∃ c : M, ZFSet.pair a.1 c.1 ∈ g₁ ∧ ZFSet.pair c.1 d.1 ∈ ι := fun a d ↦ by
      rw [hh1Eq, hall1 a d, hg1Eq]
    have hs2 : ∀ a d : M, ZFSet.pair a.1 d.1 ∈ h ↔
        ∃ c : M, ZFSet.pair a.1 c.1 ∈ g₂ ∧ ZFSet.pair c.1 d.1 ∈ ι := fun a d ↦ by
      rw [hh2Eq, hall2 a d, hg2Eq]
    exact ZFSet.ext fun z ↦ ⟨fun hz ↦ hsub hg1M hg1F hg2F hs1 hs2 hz,
      fun hz ↦ hsub hg2M hg2F hg1F hs2 hs1 hz⟩

/-- For any infinite `M`-cardinal `μ` and ordinals `α, β ≤ μ`, the product
`α.toZFSet.prod β.toZFSet` injects inside `M` into `μ.toZFSet`. -/
theorem IsZFModel.exists_prod_inj_cardinal (hZF : M.IsZFModel) {μ α β : Ordinal.{u}}
    (hωμ : Ordinal.omega0 ≤ μ) (hμC : M.IsInnerModelCardinal μ)
    (hαμ : α ≤ μ) (hβμ : β ≤ μ) :
    ∃ j ∈ M, ZFSet.IsZFInjection (α.toZFSet.prod β.toZFSet) μ.toZFSet j := by
  have hrud := hZF.isRudimentaryClosed
  have hαM := hZF.stToZFSet_mm_ofle hαμ hμC.1
  have hβM := hZF.stToZFSet_mm_ofle hβμ hμC.1
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self hωμ hμC
  let j := ZFSet.funcRestrict π (α.toZFSet.prod β.toZFSet)
  have hjM : j ∈ M := hZF.funcRestrict_mem hπM (hrud.prod_mem hαM hβM)
  have hsub : α.toZFSet.prod β.toZFSet ⊆ μ.toZFSet.prod μ.toZFSet := fun z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨ao, hao, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
    obtain ⟨bo, hbo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
    exact ZFSet.pair_mem_prod.mpr
      ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (hao.trans_le hαμ),
       Ordinal.toZFSet_mem_toZFSet_iff.mpr (hbo.trans_le hβμ)⟩
  refine ⟨j, hjM, ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩,
    fun a₁ ha₁ a₂ ha₂ y h1 h2 ↦ ?_⟩
  · obtain ⟨hz', x, hx, y, rfl⟩ := ZFSet.mem_funcRestrict_iff.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, (ZFSet.pair_mem_prod.mp (hπ.1.1 hz')).2⟩
  · obtain ⟨y, hay, huniq⟩ := hπ.1.2 a (hsub ha)
    refine ⟨y, ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hay, ha⟩, fun c hc ↦
      huniq c (ZFSet.pair_mem_funcRestrict_iff.mp hc).1⟩
  · exact hπ.2 a₁ (hsub ha₁) a₂ (hsub ha₂) y
      (ZFSet.pair_mem_funcRestrict_iff.mp h1).1 (ZFSet.pair_mem_funcRestrict_iff.mp h2).1

/-! ### 2. Internal Small CCC Subposet Closure -/

/-- **Small CCC Subposet Closure**: inside any transitive `ZFC`-model `N`, given an `N`-ccc poset
`(Q, leQ, oneQ)` and a family `𝒟 ∈ N` of dense subsets with `f𝒟 : 𝒟 ↪ λ`, there exist an
`N`-cardinal `θ₀ ≤ max λ ω` (`∅ ∈ θ₀.toZFSet`), an order-isomorphic `N`-ccc subposet
`(θ₀, le₀, ∅)` via `b : θ₀ ≃ Qs ⊆ Q` sending `∅ ↦ oneQ`, and a code `Dcode ⊆ λ × θ₀` whose
slices are dense in `(θ₀, le₀)` and map under `b` into the corresponding dense sets in `𝒟`. -/
theorem IsZFCModel.exists_small_ccc_subposet (hN : N.IsZFCModel)
    {lam : Ordinal.{u}} (hlamC : N.IsInnerModelCardinal lam)
    {Q leQ oneQ 𝒟 f𝒟 : ZFSet.{u}}
    (hCCC : N.HasModelCCC Q leQ oneQ)
    (h𝒟M : 𝒟 ∈ N) (h𝒟dense : ∀ D ∈ 𝒟, IsModelDenseSubset Q leQ D)
    (hf𝒟M : f𝒟 ∈ N) (hf𝒟 : ZFSet.IsZFInjection 𝒟 lam.toZFSet f𝒟) :
    ∃ θ₀ : Ordinal.{u}, N.IsInnerModelCardinal θ₀ ∧ θ₀ ≤ max lam Ordinal.omega0 ∧
      (∅ : ZFSet.{u}) ∈ θ₀.toZFSet ∧
      ∃ Qs le₀ b Dcode : ZFSet.{u},
        Qs ∈ N ∧ Qs ⊆ Q ∧ oneQ ∈ Qs ∧
        le₀ ∈ N ∧ b ∈ N ∧ Dcode ∈ N ∧
        N.HasModelCCC θ₀.toZFSet le₀ ∅ ∧
        ZFSet.IsZFBijection θ₀.toZFSet Qs b ∧
        ZFSet.pair ∅ oneQ ∈ b ∧
        (∀ a₁ a₂ x₁ x₂, ZFSet.pair a₁ x₁ ∈ b → ZFSet.pair a₂ x₂ ∈ b →
          (ZFSet.pair a₁ a₂ ∈ le₀ ↔ ZFSet.pair x₁ x₂ ∈ leQ)) ∧
        Dcode ⊆ lam.toZFSet.prod θ₀.toZFSet ∧
        ∀ D ∈ 𝒟, ∀ ξ, ZFSet.pair D ξ ∈ f𝒟 →
          IsModelDenseSubset θ₀.toZFSet le₀
            (θ₀.toZFSet.sep fun q ↦ ZFSet.pair ξ q ∈ Dcode) ∧
          ∀ q ∈ θ₀.toZFSet, ZFSet.pair ξ q ∈ Dcode →
            ∀ x, ZFSet.pair q x ∈ b → x ∈ D := by
  have hZF := hN.isZFModel
  have htr := hZF.isTransitiveClass
  have hrud := hZF.isRudimentaryClosed
  have hcomp := hZF.satisfiesComprehension
  have hQpos := hCCC.1
  have hQM := hCCC.2.1
  have hleQM := hCCC.2.2.1
  have honeQM := hCCC.2.2.2.1
  have h0N : (∅ : ZFSet.{u}) ∈ N := hrud.empty_mem
  have hωN : Ordinal.omega0.toZFSet ∈ N := hZF.stOmg0_toZFSet_mem
  have hωC : N.IsInnerModelCardinal Ordinal.omega0 :=
    Cardinal.ord_aleph0 ▸ isInnerModelCardinal_ord ℵ₀ (Cardinal.ord_aleph0.symm ▸ hωN)
  let μ : Ordinal.{u} := max lam Ordinal.omega0
  have hμC : N.IsInnerModelCardinal μ := by
    rcases le_total lam Ordinal.omega0 with h | h
    · simpa only [μ, max_eq_right h] using hωC
    · simpa only [μ, max_eq_left h] using hlamC
  have hωμ : Ordinal.omega0 ≤ μ := le_max_right _ _
  have hlamμ : lam ≤ μ := le_max_left _ _
  have hμN : μ.toZFSet ∈ N := hμC.1
  have hlamN : lam.toZFSet ∈ N := hlamC.1
  obtain ⟨π, hπN, hπ⟩ := hZF.stExst_isZFInjection_prod_self hωμ hμC
  have hωsubμ : Ordinal.omega0.toZFSet ⊆ μ.toZFSet := fun z hz ↦ by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hα.trans_le hωμ)
  have hlamsubμ : lam.toZFSet ⊆ μ.toZFSet := fun z hz ↦ by
    obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (hα.trans_le hlamμ)
  -- Step 1: Fix choice functions `chD : Q × 𝒟 → Q` and `chC : Q × Q → Q` in `N`.
  let Rdense : ZFSet.{u} := ((Q.prod 𝒟).prod Q).sep fun z ↦
    ∃ q D d : N, z = ZFSet.pair (ZFSet.pair q.1 D.1) d.1 ∧
      d.1 ∈ D.1 ∧ ZFSet.pair d.1 q.1 ∈ leQ
  have hRdenseN : Rdense ∈ N := by
    have hDef : N.StDef 1 (fun xs ↦ ∃ q D d : N,
        (xs 0).1 = ZFSet.pair (ZFSet.pair q.1 D.1) d.1 ∧
          d.1 ∈ D.1 ∧ ZFSet.pair d.1 q.1 ∈ leQ) :=
      -- Under ∃ q D d qD: 0:qD, 1:d, 2:D, 3:q, 4:z
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![3, 2, 0]).and <|
        ((isDef_isPair htr).relabel ![0, 1, 4]).and <|
        (StDef.of_mem 1 2).and <|
        stDef_pairMem_const htr ⟨leQ, hleQM⟩ 1 3).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨q, D, d, hz, hdD, hdq⟩ ↦
              ⟨q, D, d, ⟨_, hrud.pair_mem q.2 D.2⟩, rfl, hz, hdD, hdq⟩,
            fun ⟨q, D, d, qD, hqD, hz, hdD, hdq⟩ ↦
              ⟨q, D, d, by rwa [hqD] at hz, hdD, hdq⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem (hrud.prod_mem hQM h𝒟M) hQM)
  obtain ⟨chD, hchDN, hchDFunc, hchDSub⟩ := hN.exists_choice_func
    (hrud.prod_mem hQM h𝒟M) hQM hRdenseN fun p hp ↦ by
      obtain ⟨q, hq, D, hD, rfl⟩ := ZFSet.mem_prod.mp hp
      obtain ⟨d, hdD, hdq⟩ := (h𝒟dense D hD).2 q hq
      have hdQ : d ∈ Q := (h𝒟dense D hD).1 hdD
      exact ⟨d, hdQ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hdQ⟩,
        ⟨q, htr.mem_of_mem hQM hq⟩, ⟨D, htr.mem_of_mem h𝒟M hD⟩,
        ⟨d, htr.mem_of_mem hQM hdQ⟩, rfl, hdD, hdq⟩⟩
  have hchDSpec : ∀ q D d, ZFSet.pair (ZFSet.pair q D) d ∈ chD →
      d ∈ D ∧ ZFSet.pair d q ∈ leQ := by
    intro q D d h
    obtain ⟨_, q', D', d', hEq, hdD, hdq⟩ := ZFSet.mem_sep.mp (hchDSub _ _ h)
    obtain ⟨h1, rfl⟩ := ZFSet.pair_injective hEq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
    exact ⟨hdD, hdq⟩
  let Rcompat : ZFSet.{u} := ((Q.prod Q).prod Q).sep fun z ↦
    ∃ q₁ q₂ r : N, z = ZFSet.pair (ZFSet.pair q₁.1 q₂.1) r.1 ∧
      ((ZFSet.pair r.1 q₁.1 ∈ leQ ∧ ZFSet.pair r.1 q₂.1 ∈ leQ) ∨
        ((¬ ∃ s : N, s.1 ∈ Q ∧ ZFSet.pair s.1 q₁.1 ∈ leQ ∧
            ZFSet.pair s.1 q₂.1 ∈ leQ) ∧ r.1 = oneQ))
  have hRcompatN : Rcompat ∈ N := by
    have hDef : N.StDef 1 (fun xs ↦ ∃ q₁ q₂ r : N,
        (xs 0).1 = ZFSet.pair (ZFSet.pair q₁.1 q₂.1) r.1 ∧
          ((ZFSet.pair r.1 q₁.1 ∈ leQ ∧ ZFSet.pair r.1 q₂.1 ∈ leQ) ∨
            ((¬ ∃ s : N, s.1 ∈ Q ∧ ZFSet.pair s.1 q₁.1 ∈ leQ ∧
                ZFSet.pair s.1 q₂.1 ∈ leQ) ∧ r.1 = oneQ))) :=
      -- Under ∃ q₁ q₂ r q12: 0:q12, 1:r, 2:q₂, 3:q₁, 4:z
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![3, 2, 0]).and <|
        ((isDef_isPair htr).relabel ![0, 1, 4]).and <|
        (((stDef_pairMem_const htr ⟨leQ, hleQM⟩ 1 3).and
            (stDef_pairMem_const htr ⟨leQ, hleQM⟩ 1 2)).or <|
          ((StDef.ex <| (StDef.of_mem_const 0 ⟨Q, hQM⟩).and <|
            (stDef_pairMem_const htr ⟨leQ, hleQM⟩ 0 4).and
            (stDef_pairMem_const htr ⟨leQ, hleQM⟩ 0 3)).not).and
            (StDef.of_const_eq 1 ⟨oneQ, honeQM⟩))).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          exact ⟨fun ⟨q₁, q₂, r, hz, hbr⟩ ↦
              ⟨q₁, q₂, r, ⟨_, hrud.pair_mem q₁.2 q₂.2⟩, rfl, hz, hbr⟩,
            fun ⟨q₁, q₂, r, q12, hq12, hz, hbr⟩ ↦
              ⟨q₁, q₂, r, by rwa [hq12] at hz, hbr⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem (hrud.prod_mem hQM hQM) hQM)
  obtain ⟨chC, hchCN, hchCFunc, hchCSub⟩ := hN.exists_choice_func
    (hrud.prod_mem hQM hQM) hQM hRcompatN fun p hp ↦ by
      obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := ZFSet.mem_prod.mp hp
      by_cases hex : ∃ s : N,
          s.1 ∈ Q ∧ ZFSet.pair s.1 q₁ ∈ leQ ∧ ZFSet.pair s.1 q₂ ∈ leQ
      · obtain ⟨s, hsQ, hs1, hs2⟩ := hex
        exact ⟨s.1, hsQ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hsQ⟩,
          ⟨q₁, htr.mem_of_mem hQM hq₁⟩, ⟨q₂, htr.mem_of_mem hQM hq₂⟩, s, rfl,
          .inl ⟨hs1, hs2⟩⟩⟩
      · exact ⟨oneQ, hQpos.1, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hQpos.1⟩,
          ⟨q₁, htr.mem_of_mem hQM hq₁⟩, ⟨q₂, htr.mem_of_mem hQM hq₂⟩,
          ⟨oneQ, honeQM⟩, rfl, .inr ⟨hex, rfl⟩⟩⟩
  have hchCSpec : ∀ q₁ q₂ r, ZFSet.pair (ZFSet.pair q₁ q₂) r ∈ chC →
      (∃ s ∈ Q, ZFSet.pair s q₁ ∈ leQ ∧ ZFSet.pair s q₂ ∈ leQ) →
      ZFSet.pair r q₁ ∈ leQ ∧ ZFSet.pair r q₂ ∈ leQ := by
    intro q₁ q₂ r h ⟨s, hsQ, hs1, hs2⟩
    obtain ⟨_, q₁', q₂', r', hEq, hbr⟩ := ZFSet.mem_sep.mp (hchCSub _ _ h)
    obtain ⟨h1, rfl⟩ := ZFSet.pair_injective hEq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h1
    rcases hbr with hok | ⟨hno, _⟩
    · exact hok
    · exact (hno ⟨⟨s, htr.mem_of_mem hQM hsQ⟩, hsQ, hs1, hs2⟩).elim
  -- Step 2: Build the `ω`-chain `F` with `S_0 = {oneQ}` and closure under `chD`, `chC`.
  let Step : N → N → N → Prop := fun _ g y ↦
    let prev := g.1.ran.sUnion
    ∀ z : N, z.1 ∈ y.1 ↔
      z.1 = oneQ ∨ z.1 ∈ prev ∨
      (z.1 ∈ Q ∧ ∃ q D : N, q.1 ∈ prev ∧ D.1 ∈ 𝒟 ∧
        ZFSet.pair (ZFSet.pair q.1 D.1) z.1 ∈ chD) ∨
      (z.1 ∈ Q ∧ ∃ q₁ q₂ : N, q₁.1 ∈ prev ∧ q₂.1 ∈ prev ∧
        ZFSet.pair (ZFSet.pair q₁.1 q₂.1) z.1 ∈ chC)
  have hStepDef : N.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) := by
    have hDbr : N.StDef 2 (fun ys ↦ (ys 0).1 ∈ Q ∧ ∃ q D : N,
        q.1 ∈ (ys 1).1 ∧ D.1 ∈ 𝒟 ∧ ZFSet.pair (ZFSet.pair q.1 D.1) (ys 0).1 ∈ chD) :=
      -- Under ∃ q D qD: 0:qD, 1:D, 2:q, 3:z, 4:prev
      ((StDef.of_mem_const 0 ⟨Q, hQM⟩).and <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem 2 4).and <| (StDef.of_mem_const 1 ⟨𝒟, h𝒟M⟩).and <|
        ((isDef_isPair htr).relabel ![2, 1, 0]).and <|
        stDef_pairMem_const htr ⟨chD, hchDN⟩ 0 3).congr fun ys ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨q, D, hq, hD, h⟩ ↦
                ⟨q, D, ⟨_, hrud.pair_mem q.2 D.2⟩, hq, hD, rfl, h⟩,
             fun ⟨q, D, qD, hq, hD, hqD, h⟩ ↦ ⟨q, D, hq, hD, hqD ▸ h⟩⟩
    have hCbr : N.StDef 2 (fun ys ↦ (ys 0).1 ∈ Q ∧ ∃ q₁ q₂ : N,
        q₁.1 ∈ (ys 1).1 ∧ q₂.1 ∈ (ys 1).1 ∧
          ZFSet.pair (ZFSet.pair q₁.1 q₂.1) (ys 0).1 ∈ chC) :=
      -- Under ∃ q₁ q₂ q12: 0:q12, 1:q₂, 2:q₁, 3:z, 4:prev
      ((StDef.of_mem_const 0 ⟨Q, hQM⟩).and <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_mem 2 4).and <| (StDef.of_mem 1 4).and <|
        ((isDef_isPair htr).relabel ![2, 1, 0]).and <|
        stDef_pairMem_const htr ⟨chC, hchCN⟩ 0 3).congr fun ys ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact and_congr_right fun _ ↦
            ⟨fun ⟨q₁, q₂, h1, h2, h⟩ ↦
                ⟨q₁, q₂, ⟨_, hrud.pair_mem q₁.2 q₂.2⟩, h1, h2, rfl, h⟩,
             fun ⟨q₁, q₂, q12, h1, h2, hq12, h⟩ ↦ ⟨q₁, q₂, h1, h2, hq12 ▸ h⟩⟩
    -- Under ∃ r prev: 0:prev, 1:r, 2:x, 3:g, 4:y
    -- Under ∀ z:      0:z, 1:prev, 2:r, 3:x, 4:g, 5:y
    refine (StDef.ex <| StDef.ex <|
      ((isDef_isRan htr).relabel ![3, 1]).and <|
      ((isDef_isSUnion htr).relabel ![1, 0]).and <|
      StDef.all <| (StDef.of_mem 0 5).iff <|
        (StDef.of_const_eq 0 ⟨oneQ, honeQM⟩).or <|
        (StDef.of_mem 0 1).or <|
        (hDbr.relabel ![0, 1]).or <|
        (hCbr.relabel ![0, 1])).congr fun xs ↦ ?_
    simp only [Step, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Subtype.ext_iff]
    refine ⟨fun hall ↦ ?_, fun ⟨r, prev, hr, hprev, hall⟩ z ↦ ?_⟩
    · have hrN := hZF.ran_mem (xs 1).2
      exact ⟨⟨_, hrN⟩, ⟨_, hrud.sUnion_mem hrN⟩, rfl, rfl, hall⟩
    · have hprevEq : prev.1 = (xs 1).1.ran.sUnion := by rw [hprev, hr]
      simpa only [hprevEq] using hall z
  have hStepExUniq : ∀ (α : Ordinal.{u}) (hα : α < Ordinal.omega0) (g : N),
      N.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hωN⟩ g →
      ∃! y : N, Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hωN⟩ g y := by
    intro α _ g _
    let prev : ZFSet.{u} := g.1.ran.sUnion
    have hprevN : prev ∈ N := hrud.sUnion_mem (hZF.ran_mem g.2)
    let y : ZFSet.{u} := (Q ∪ prev).sep fun z ↦
      z = oneQ ∨ z ∈ prev ∨
      (z ∈ Q ∧ ∃ q D : N, q.1 ∈ prev ∧ D.1 ∈ 𝒟 ∧
        ZFSet.pair (ZFSet.pair q.1 D.1) z ∈ chD) ∨
      (z ∈ Q ∧ ∃ q₁ q₂ : N, q₁.1 ∈ prev ∧ q₂.1 ∈ prev ∧
        ZFSet.pair (ZFSet.pair q₁.1 q₂.1) z ∈ chC)
    have hyN : y ∈ N := by
      have hDef : N.StDef 1 (fun xs ↦
          (xs 0).1 = oneQ ∨ (xs 0).1 ∈ prev ∨
          ((xs 0).1 ∈ Q ∧ ∃ q D : N, q.1 ∈ prev ∧ D.1 ∈ 𝒟 ∧
            ZFSet.pair (ZFSet.pair q.1 D.1) (xs 0).1 ∈ chD) ∨
          ((xs 0).1 ∈ Q ∧ ∃ q₁ q₂ : N, q₁.1 ∈ prev ∧ q₂.1 ∈ prev ∧
            ZFSet.pair (ZFSet.pair q₁.1 q₂.1) (xs 0).1 ∈ chC)) :=
        ((StDef.of_const_eq 0 ⟨oneQ, honeQM⟩).or <|
         (StDef.of_mem_const 0 ⟨prev, hprevN⟩).or <|
         ((StDef.of_mem_const 0 ⟨Q, hQM⟩).and <| StDef.ex <| StDef.ex <| StDef.ex <|
           (StDef.of_mem_const 2 ⟨prev, hprevN⟩).and <|
           (StDef.of_mem_const 1 ⟨𝒟, h𝒟M⟩).and <|
           ((isDef_isPair htr).relabel ![2, 1, 0]).and <|
           stDef_pairMem_const htr ⟨chD, hchDN⟩ 0 3).or <|
         ((StDef.of_mem_const 0 ⟨Q, hQM⟩).and <| StDef.ex <| StDef.ex <| StDef.ex <|
           (StDef.of_mem_const 2 ⟨prev, hprevN⟩).and <|
           (StDef.of_mem_const 1 ⟨prev, hprevN⟩).and <|
           ((isDef_isPair htr).relabel ![2, 1, 0]).and <|
           stDef_pairMem_const htr ⟨chC, hchCN⟩ 0 3)).congr fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
            refine or_congr_right <| or_congr_right <| or_congr
              (and_congr_right fun _ ↦
                ⟨fun ⟨q, D, hq, hD, h⟩ ↦
                    ⟨q, D, ⟨_, hrud.pair_mem q.2 D.2⟩, hq, hD, rfl, h⟩,
                 fun ⟨q, D, qD, hq, hD, hqD, h⟩ ↦ ⟨q, D, hq, hD, hqD ▸ h⟩⟩)
              (and_congr_right fun _ ↦
                ⟨fun ⟨q₁, q₂, h1, h2, h⟩ ↦
                    ⟨q₁, q₂, ⟨_, hrud.pair_mem q₁.2 q₂.2⟩, h1, h2, rfl, h⟩,
                 fun ⟨q₁, q₂, q12, h1, h2, hq12, h⟩ ↦
                    ⟨q₁, q₂, h1, h2, hq12 ▸ h⟩⟩)
      exact hDef.sep_mem htr hcomp (hrud.union_mem hQM hprevN)
    have hmemY : ∀ z, z ∈ y ↔
        z = oneQ ∨ z ∈ prev ∨
        (z ∈ Q ∧ ∃ q D : N, q.1 ∈ prev ∧ D.1 ∈ 𝒟 ∧
          ZFSet.pair (ZFSet.pair q.1 D.1) z ∈ chD) ∨
        (z ∈ Q ∧ ∃ q₁ q₂ : N, q₁.1 ∈ prev ∧ q₂.1 ∈ prev ∧
          ZFSet.pair (ZFSet.pair q₁.1 q₂.1) z ∈ chC) := fun z ↦ by
      dsimp only [y]
      rw [ZFSet.mem_sep]
      refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      rcases h with rfl | hp | ⟨hzQ, _⟩ | ⟨hzQ, _⟩
      · exact ZFSet.mem_union.mpr (.inl hQpos.1)
      · exact ZFSet.mem_union.mpr (.inr hp)
      · exact ZFSet.mem_union.mpr (.inl hzQ)
      · exact ZFSet.mem_union.mpr (.inl hzQ)
    refine ⟨⟨y, hyN⟩, fun z ↦ hmemY z.1, fun y' hy' ↦ Subtype.ext (ZFSet.ext fun z ↦
      ⟨fun hz ↦ (hmemY z).mpr ((hy' ⟨z, htr.mem_of_mem y'.2 hz⟩).mp hz),
       fun hz ↦ (hy' ⟨z, htr.mem_of_mem hyN hz⟩).mpr ((hmemY z).mp hz)⟩)⟩
  obtain ⟨⟨F, hFN⟩, hFrec, _⟩ := hZF.transfiniteRecursion hωN hStepDef hStepExUniq
  have hFPF : F.IsPartialFunc := hFrec.2.1
  have hFdom : F.dom = Ordinal.omega0.toZFSet := hFrec.2.2.1
  let Qs : ZFSet.{u} := F.ran.sUnion
  have hQsN : Qs ∈ N := hrud.sUnion_mem (hZF.ran_mem hFN)
  -- Per-stage value `S n` for `n : ℕ`.
  have hSEx : ∀ n : ℕ, ∃ Sn ∈ N,
      ZFSet.pair ((n : Ordinal.{u}).toZFSet) Sn ∈ F := fun n ↦ by
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    obtain ⟨Sn, hSn⟩ := ZFSet.mem_dom_iff.mp (hFdom.symm ▸ hnω)
    exact ⟨Sn, pair_right_mem htr (htr.mem_of_mem hFN hSn), hSn⟩
  have hFsubQ : ∀ m S, ZFSet.pair m S ∈ F → S ⊆ Q := by
    intro m S hmS
    have hmω : m ∈ Ordinal.omega0.toZFSet := hFdom ▸ ZFSet.mem_dom_iff.mpr ⟨S, hmS⟩
    obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
    clear hmω
    revert hαω hmS
    induction α using WellFoundedLT.induction generalizing S with
    | ind α ih =>
      intro hαω hmS
      have hαmem : α.toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr hαω
      have hαN := htr.mem_of_mem hωN hαmem
      have hSN := pair_right_mem htr (htr.mem_of_mem hFN hmS)
      have hSt := hFrec.2.2.2 ⟨α.toZFSet, hαN⟩ hαmem
        ⟨ZFSet.funcRestrict F α.toZFSet, hZF.funcRestrict_mem hFN hαN⟩ ⟨S, hSN⟩ rfl hmS
      intro z hz
      rcases (hSt ⟨z, htr.mem_of_mem hSN hz⟩).mp hz with
        rfl | hprev | ⟨hzQ, _⟩ | ⟨hzQ, _⟩
      · exact hQpos.1
      · obtain ⟨S', hS'r, hzS'⟩ := ZFSet.mem_sUnion.mp hprev
        obtain ⟨βz, hβS'⟩ := ZFSet.mem_ran_iff.mp hS'r
        obtain ⟨hβF, hβα⟩ := ZFSet.pair_mem_funcRestrict_iff.mp hβS'
        obtain ⟨β, hβlt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβα
        exact ih β hβlt S' (hβlt.trans hαω) hβF hzS'
      · exact hzQ
      · exact hzQ
  have hQssub : Qs ⊆ Q := fun z hz ↦ by
    obtain ⟨S, hSr, hzS⟩ := ZFSet.mem_sUnion.mp hz
    obtain ⟨m, hmS⟩ := ZFSet.mem_ran_iff.mp hSr
    exact hFsubQ m S hmS hzS
  have honeQs : oneQ ∈ Qs := by
    obtain ⟨S0, hS0N, h0S0⟩ := hSEx 0
    have h0ω : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
    have h0mN := htr.mem_of_mem hωN h0ω
    have hSt := hFrec.2.2.2 ⟨_, h0mN⟩ h0ω
      ⟨ZFSet.funcRestrict F _, hZF.funcRestrict_mem hFN h0mN⟩ ⟨S0, hS0N⟩ rfl h0S0
    have honeS0 : oneQ ∈ S0 := (hSt ⟨oneQ, honeQM⟩).mpr (.inl rfl)
    exact ZFSet.mem_sUnion.mpr ⟨S0, ZFSet.mem_ran_iff.mpr ⟨_, h0S0⟩, honeS0⟩
  have hSmono : ∀ {k n : ℕ} {Sk Sn : ZFSet.{u}}, k ≤ n →
      ZFSet.pair ((k : Ordinal.{u}).toZFSet) Sk ∈ F →
      ZFSet.pair ((n : Ordinal.{u}).toZFSet) Sn ∈ F → Sk ⊆ Sn := by
    intro k n Sk Sn hkn hkF hnF
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [hFPF.2 _ _ _ hkF hnF]
    · have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
      have hnN := htr.mem_of_mem hωN hnω
      have hSnN := pair_right_mem htr (htr.mem_of_mem hFN hnF)
      have hSt := hFrec.2.2.2 ⟨_, hnN⟩ hnω
        ⟨ZFSet.funcRestrict F _, hZF.funcRestrict_mem hFN hnN⟩ ⟨Sn, hSnN⟩ rfl hnF
      intro z hz
      refine (hSt ⟨z, htr.mem_of_mem (pair_right_mem htr (htr.mem_of_mem hFN hkF)) hz⟩).mpr
        (.inr (.inl (ZFSet.mem_sUnion.mpr ⟨Sk, ZFSet.mem_ran_iff.mpr
          ⟨(k : Ordinal.{u}).toZFSet, ZFSet.pair_mem_funcRestrict_iff.mpr
            ⟨hkF, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)⟩⟩, hz⟩)))
  have hPrevEq : ∀ (n : ℕ) {Sn : ZFSet.{u}},
      ZFSet.pair ((n : Ordinal.{u}).toZFSet) Sn ∈ F →
      (ZFSet.funcRestrict F ((n + 1 : ℕ) : Ordinal.{u}).toZFSet).ran.sUnion = Sn := by
    intro n Sn hnF
    refine ZFSet.ext fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨Sk, hSk, hzSk⟩ := ZFSet.mem_sUnion.mp hz
      obtain ⟨kz, hkSk⟩ := ZFSet.mem_ran_iff.mp hSk
      obtain ⟨hkF, hkn⟩ := ZFSet.pair_mem_funcRestrict_iff.mp hkSk
      obtain ⟨ko, hklt, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hkn
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hklt.trans (Ordinal.natCast_lt_omega0 (n + 1)))
      have hklen : k ≤ n := Nat.lt_succ_iff.mp (Nat.cast_lt.mp hklt)
      exact hSmono hklen hkF hnF hzSk
    · exact ZFSet.mem_sUnion.mpr ⟨Sn, ZFSet.mem_ran_iff.mpr
        ⟨(n : Ordinal.{u}).toZFSet, ZFSet.pair_mem_funcRestrict_iff.mpr
          ⟨hnF, Ordinal.toZFSet_mem_toZFSet_iff.mpr
            (Nat.cast_lt.mpr (Nat.lt_succ_self n))⟩⟩, hz⟩
  -- Closure of `Qs` under `chD` and `chC`.
  have hQsChD : ∀ q ∈ Qs, ∀ D ∈ 𝒟, ∀ d,
      ZFSet.pair (ZFSet.pair q D) d ∈ chD → d ∈ Qs := by
    intro q hq D hD d hcd
    obtain ⟨S, hSr, hqS⟩ := ZFSet.mem_sUnion.mp hq
    obtain ⟨m, hmS⟩ := ZFSet.mem_ran_iff.mp hSr
    have hmω : m ∈ Ordinal.omega0.toZFSet := hFdom ▸ ZFSet.mem_dom_iff.mpr ⟨S, hmS⟩
    obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
    obtain ⟨Sn1, hSn1N, hn1F⟩ := hSEx (n + 1)
    have hn1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
    have hn1N := htr.mem_of_mem hωN hn1ω
    have hSt := hFrec.2.2.2 ⟨_, hn1N⟩ hn1ω
      ⟨ZFSet.funcRestrict F _, hZF.funcRestrict_mem hFN hn1N⟩ ⟨Sn1, hSn1N⟩ rfl hn1F
    have hdQ : d ∈ Q := (ZFSet.pair_mem_prod.mp (hchDFunc.1 hcd)).2
    have hdSn1 : d ∈ Sn1 := by
      refine (hSt ⟨d, htr.mem_of_mem hQM hdQ⟩).mpr (.inr (.inr (.inl ⟨hdQ,
        ⟨q, htr.mem_of_mem hQsN hq⟩, ⟨D, htr.mem_of_mem h𝒟M hD⟩, ?_, hD, hcd⟩)))
      rw [hPrevEq n hmS]; exact hqS
    exact ZFSet.mem_sUnion.mpr ⟨Sn1, ZFSet.mem_ran_iff.mpr ⟨_, hn1F⟩, hdSn1⟩
  have hQsChC : ∀ q₁ ∈ Qs, ∀ q₂ ∈ Qs, ∀ r,
      ZFSet.pair (ZFSet.pair q₁ q₂) r ∈ chC → r ∈ Qs := by
    intro q₁ hq₁ q₂ hq₂ r hcr
    obtain ⟨S₁, hS₁r, hq₁S₁⟩ := ZFSet.mem_sUnion.mp hq₁
    obtain ⟨m₁, hm₁S₁⟩ := ZFSet.mem_ran_iff.mp hS₁r
    obtain ⟨α₁, hα₁ω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
      (hFdom ▸ ZFSet.mem_dom_iff.mpr ⟨S₁, hm₁S₁⟩)
    obtain ⟨n₁, rfl⟩ := Ordinal.lt_omega0.mp hα₁ω
    obtain ⟨S₂, hS₂r, hq₂S₂⟩ := ZFSet.mem_sUnion.mp hq₂
    obtain ⟨m₂, hm₂S₂⟩ := ZFSet.mem_ran_iff.mp hS₂r
    obtain ⟨α₂, hα₂ω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
      (hFdom ▸ ZFSet.mem_dom_iff.mpr ⟨S₂, hm₂S₂⟩)
    obtain ⟨n₂, rfl⟩ := Ordinal.lt_omega0.mp hα₂ω
    let n := max n₁ n₂
    obtain ⟨Sn, _, hnF⟩ := hSEx n
    obtain ⟨Sn1, hSn1N, hn1F⟩ := hSEx (n + 1)
    have hq₁Sn : q₁ ∈ Sn := hSmono (le_max_left n₁ n₂) hm₁S₁ hnF hq₁S₁
    have hq₂Sn : q₂ ∈ Sn := hSmono (le_max_right n₁ n₂) hm₂S₂ hnF hq₂S₂
    have hn1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
    have hn1N := htr.mem_of_mem hωN hn1ω
    have hSt := hFrec.2.2.2 ⟨_, hn1N⟩ hn1ω
      ⟨ZFSet.funcRestrict F _, hZF.funcRestrict_mem hFN hn1N⟩ ⟨Sn1, hSn1N⟩ rfl hn1F
    have hrQ : r ∈ Q := (ZFSet.pair_mem_prod.mp (hchCFunc.1 hcr)).2
    have hrSn1 : r ∈ Sn1 := by
      refine (hSt ⟨r, htr.mem_of_mem hQM hrQ⟩).mpr (.inr (.inr (.inr ⟨hrQ,
        ⟨q₁, htr.mem_of_mem hQsN hq₁⟩,
        ⟨q₂, htr.mem_of_mem hQsN hq₂⟩, ?_, ?_, hcr⟩)))
      · rw [hPrevEq n hnF]; exact hq₁Sn
      · rw [hPrevEq n hnF]; exact hq₂Sn
    exact ZFSet.mem_sUnion.mpr ⟨Sn1, ZFSet.mem_ran_iff.mpr ⟨_, hn1F⟩, hrSn1⟩
  -- Step 3: Prove every stage `S_n` injects into `μ` in `N`, then combine into `ι : Qs ↪ μ`.
  let tag0 : ZFSet.{u} := ((0 : ℕ) : Ordinal.{u}).toZFSet
  let tag1 : ZFSet.{u} := ((1 : ℕ) : Ordinal.{u}).toZFSet
  let tag2 : ZFSet.{u} := ((2 : ℕ) : Ordinal.{u}).toZFSet
  have htag0μ : tag0 ∈ μ.toZFSet :=
    hωsubμ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0))
  have htag1μ : tag1 ∈ μ.toZFSet :=
    hωsubμ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 1))
  have htag2μ : tag2 ∈ μ.toZFSet :=
    hωsubμ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 2))
  have htag0N : tag0 ∈ N := htr.mem_of_mem hμN htag0μ
  have htag1N : tag1 ∈ N := htr.mem_of_mem hμN htag1μ
  have htag2N : tag2 ∈ N := htr.mem_of_mem hμN htag2μ
  have htag01 : tag0 ≠ tag1 := fun h ↦ by
    have h1 := Ordinal.toZFSet_injective h; norm_num at h1
  have htag02 : tag0 ≠ tag2 := fun h ↦ by
    have h1 := Ordinal.toZFSet_injective h; norm_num at h1
  have htag12 : tag1 ≠ tag2 := fun h ↦ by
    have h1 := Ordinal.toZFSet_injective h; norm_num at h1
  have hStageInj : ∀ n : ℕ, ∀ Sn, ZFSet.pair ((n : Ordinal.{u}).toZFSet) Sn ∈ F →
      ∃ e ∈ N, ZFSet.IsZFInjection Sn μ.toZFSet e := by
    intro n
    induction n with
    | zero =>
      intro S0 h0F
      have hS0N := pair_right_mem htr (htr.mem_of_mem hFN h0F)
      have h0ω : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
      have h0mN := htr.mem_of_mem hωN h0ω
      have hSt := hFrec.2.2.2 ⟨_, h0mN⟩ h0ω
        ⟨ZFSet.funcRestrict F _, hZF.funcRestrict_mem hFN h0mN⟩ ⟨S0, hS0N⟩ rfl h0F
      have hprev0 : (ZFSet.funcRestrict F ((0 : ℕ) : Ordinal.{u}).toZFSet).ran.sUnion = ∅ :=
        ZFSet.ext fun z ↦ ⟨fun hz ↦ by
          obtain ⟨S', hS'r, _⟩ := ZFSet.mem_sUnion.mp hz
          obtain ⟨βz, hβ⟩ := ZFSet.mem_ran_iff.mp hS'r
          have h00 : ((0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by simp
          exact (ZFSet.notMem_empty _ (h00 ▸ (ZFSet.pair_mem_funcRestrict_iff.mp hβ).2)).elim,
          fun hz ↦ (ZFSet.notMem_empty _ hz).elim⟩
      have hS0eq : S0 = {oneQ} := ZFSet.ext fun z ↦ by
        rw [ZFSet.mem_singleton]
        refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ (hSt ⟨oneQ, honeQM⟩).mpr (.inl rfl)⟩
        rcases (hSt ⟨z, htr.mem_of_mem hS0N hz⟩).mp hz with
          rfl | h | ⟨_, q, _, hq, _⟩ | ⟨_, q₁, _, hq₁, _⟩
        · rfl
        · exact (ZFSet.notMem_empty _ (hprev0 ▸ h)).elim
        · exact (ZFSet.notMem_empty _ (hprev0 ▸ hq)).elim
        · exact (ZFSet.notMem_empty _ (hprev0 ▸ hq₁)).elim
      refine ⟨{ZFSet.pair oneQ tag0}, hrud.singleton_mem (hrud.pair_mem honeQM htag0N),
        ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ _ _ _ ↦ ?_⟩
      · rw [ZFSet.mem_singleton.mp hz, hS0eq]
        exact ZFSet.pair_mem_prod.mpr ⟨ZFSet.mem_singleton.mpr rfl, htag0μ⟩
      · rw [hS0eq, ZFSet.mem_singleton] at ha; subst ha
        exact ⟨tag0, ZFSet.mem_singleton.mpr rfl, fun y hy ↦
          (ZFSet.pair_injective (ZFSet.mem_singleton.mp hy)).2⟩
      · rw [hS0eq, ZFSet.mem_singleton] at ha₁ ha₂; exact ha₁.trans ha₂.symm
    | succ n ih =>
      intro Sn1 hn1F
      obtain ⟨Sn, hSnN, hnF⟩ := hSEx n
      obtain ⟨e, heN, heInj⟩ := ih Sn hnF
      have hSn1N := pair_right_mem htr (htr.mem_of_mem hFN hn1F)
      have hn1ω : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
      have hn1N := htr.mem_of_mem hωN hn1ω
      have hSt := hFrec.2.2.2 ⟨_, hn1N⟩ hn1ω
        ⟨ZFSet.funcRestrict F _, hZF.funcRestrict_mem hFN hn1N⟩ ⟨Sn1, hSn1N⟩ rfl hn1F
      have hPrevSn := hPrevEq n hnF
      have honeSn : oneQ ∈ Sn := by
        obtain ⟨S0, hS0N, h0F⟩ := hSEx 0
        have h0ω : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
        have h0mN := htr.mem_of_mem hωN h0ω
        have hSt0 := hFrec.2.2.2 ⟨_, h0mN⟩ h0ω
          ⟨ZFSet.funcRestrict F _, hZF.funcRestrict_mem hFN h0mN⟩ ⟨S0, hS0N⟩ rfl h0F
        exact hSmono (Nat.zero_le n) h0F hnF ((hSt0 ⟨oneQ, honeQM⟩).mpr (.inl rfl))
      let tripleCode : ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → ZFSet.{u} → Prop :=
        fun tag a b w ↦ ∃ u : N, ZFSet.pair (ZFSet.pair a b) u.1 ∈ π ∧
          ZFSet.pair (ZFSet.pair tag u.1) w ∈ π
      have hTripleDef : ∀ {tag : ZFSet.{u}}, tag ∈ N →
          N.StDef 3 (fun ys ↦ tripleCode tag (ys 0).1 (ys 1).1 (ys 2).1) := fun {tag} htag ↦
        -- Under ∃ u ab tu t: 0:t, 1:tu, 2:ab, 3:u, 4:a, 5:b, 6:w
        (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
          (StDef.of_const_eq 0 ⟨tag, htag⟩).and <|
          ((isDef_isPair htr).relabel ![4, 5, 2]).and <|
          (stDef_pairMem_const htr ⟨π, hπN⟩ 2 3).and <|
          ((isDef_isPair htr).relabel ![0, 3, 1]).and <|
          stDef_pairMem_const htr ⟨π, hπN⟩ 1 6).congr fun ys ↦ by
            simp only [tripleCode, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, Subtype.ext_iff]
            exact ⟨fun ⟨u, h1, h2⟩ ↦ ⟨u, ⟨_, hrud.pair_mem (ys 0).2 (ys 1).2⟩,
                ⟨_, hrud.pair_mem htag u.2⟩, ⟨tag, htag⟩, rfl, rfl, h1, rfl, h2⟩,
              fun ⟨u, ab, tu, t, ht, hab, h1, htu, h2⟩ ↦
                ⟨u, hab ▸ h1, by rw [htu, ht] at h2; exact h2⟩⟩
      let Rstep : ZFSet.{u} := (Sn1.prod μ.toZFSet).sep fun p ↦
        ∃ z w : N, p = ZFSet.pair z.1 w.1 ∧
          ((z.1 ∈ Sn ∧ ∃ a : N, ZFSet.pair z.1 a.1 ∈ e ∧ tripleCode tag0 a.1 tag0 w.1) ∨
           (z.1 ∉ Sn ∧ ∃ q D a ξ : N, q.1 ∈ Sn ∧ D.1 ∈ 𝒟 ∧
             ZFSet.pair (ZFSet.pair q.1 D.1) z.1 ∈ chD ∧
             ZFSet.pair q.1 a.1 ∈ e ∧ ZFSet.pair D.1 ξ.1 ∈ f𝒟 ∧
             tripleCode tag1 a.1 ξ.1 w.1) ∨
           (z.1 ∉ Sn ∧ ∃ q₁ q₂ a₁ a₂ : N, q₁.1 ∈ Sn ∧ q₂.1 ∈ Sn ∧
             ZFSet.pair (ZFSet.pair q₁.1 q₂.1) z.1 ∈ chC ∧
             ZFSet.pair q₁.1 a₁.1 ∈ e ∧ ZFSet.pair q₂.1 a₂.1 ∈ e ∧
             tripleCode tag2 a₁.1 a₂.1 w.1))
      have hRstepN : Rstep ∈ N := by
        have hBrA : N.StDef 2 (fun ys ↦ (ys 0).1 ∈ Sn ∧ ∃ a : N,
            ZFSet.pair (ys 0).1 a.1 ∈ e ∧ tripleCode tag0 a.1 tag0 (ys 1).1) :=
          -- Under ∃ a t0: 0:t0, 1:a, 2:z, 3:w
          ((StDef.of_mem_const 0 ⟨Sn, hSnN⟩).and <| StDef.ex <| StDef.ex <|
            (StDef.of_const_eq 0 ⟨tag0, htag0N⟩).and <|
            (stDef_pairMem_const htr ⟨e, heN⟩ 2 1).and <|
            (hTripleDef htag0N).relabel ![1, 0, 3]).congr fun ys ↦ by
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val, Subtype.ext_iff]
              exact and_congr_right fun _ ↦
                ⟨fun ⟨a, ha, ht⟩ ↦ ⟨a, ⟨tag0, htag0N⟩, rfl, ha, ht⟩,
                 fun ⟨a, t0, ht0, ha, ht⟩ ↦ ⟨a, ha, ht0 ▸ ht⟩⟩
        have hBrB : N.StDef 2 (fun ys ↦ (ys 0).1 ∉ Sn ∧ ∃ q D a ξ : N,
            q.1 ∈ Sn ∧ D.1 ∈ 𝒟 ∧ ZFSet.pair (ZFSet.pair q.1 D.1) (ys 0).1 ∈ chD ∧
            ZFSet.pair q.1 a.1 ∈ e ∧ ZFSet.pair D.1 ξ.1 ∈ f𝒟 ∧
            tripleCode tag1 a.1 ξ.1 (ys 1).1) :=
          -- Under ∃ q D a ξ qD: 0:qD, 1:ξ, 2:a, 3:D, 4:q, 5:z, 6:w
          ((StDef.of_mem_const 0 ⟨Sn, hSnN⟩).not.and <|
            StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
              (StDef.of_mem_const 4 ⟨Sn, hSnN⟩).and <|
              (StDef.of_mem_const 3 ⟨𝒟, h𝒟M⟩).and <|
              ((isDef_isPair htr).relabel ![4, 3, 0]).and <|
              (stDef_pairMem_const htr ⟨chD, hchDN⟩ 0 5).and <|
              (stDef_pairMem_const htr ⟨e, heN⟩ 4 2).and <|
              (stDef_pairMem_const htr ⟨f𝒟, hf𝒟M⟩ 3 1).and <|
              (hTripleDef htag1N).relabel ![2, 1, 6]).congr fun ys ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            exact and_congr_right fun _ ↦
              ⟨fun ⟨q, D, a, ξ, hq, hD, hch, ha, hξ, ht⟩ ↦
                  ⟨q, D, a, ξ, ⟨_, hrud.pair_mem q.2 D.2⟩, hq, hD, rfl, hch, ha, hξ, ht⟩,
               fun ⟨q, D, a, ξ, qD, hq, hD, hqD, hch, ha, hξ, ht⟩ ↦
                  ⟨q, D, a, ξ, hq, hD, hqD ▸ hch, ha, hξ, ht⟩⟩
        have hBrC : N.StDef 2 (fun ys ↦ (ys 0).1 ∉ Sn ∧ ∃ q₁ q₂ a₁ a₂ : N,
            q₁.1 ∈ Sn ∧ q₂.1 ∈ Sn ∧
            ZFSet.pair (ZFSet.pair q₁.1 q₂.1) (ys 0).1 ∈ chC ∧
            ZFSet.pair q₁.1 a₁.1 ∈ e ∧ ZFSet.pair q₂.1 a₂.1 ∈ e ∧
            tripleCode tag2 a₁.1 a₂.1 (ys 1).1) :=
          -- Under ∃ q₁ q₂ a₁ a₂ q12: 0:q12, 1:a₂, 2:a₁, 3:q₂, 4:q₁, 5:z, 6:w
          ((StDef.of_mem_const 0 ⟨Sn, hSnN⟩).not.and <|
            StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
              (StDef.of_mem_const 4 ⟨Sn, hSnN⟩).and <|
              (StDef.of_mem_const 3 ⟨Sn, hSnN⟩).and <|
              ((isDef_isPair htr).relabel ![4, 3, 0]).and <|
              (stDef_pairMem_const htr ⟨chC, hchCN⟩ 0 5).and <|
              (stDef_pairMem_const htr ⟨e, heN⟩ 4 2).and <|
              (stDef_pairMem_const htr ⟨e, heN⟩ 3 1).and <|
              (hTripleDef htag2N).relabel ![2, 1, 6]).congr fun ys ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            exact and_congr_right fun _ ↦
              ⟨fun ⟨q₁, q₂, a₁, a₂, h1, h2, hch, ha₁, ha₂, ht⟩ ↦
                  ⟨q₁, q₂, a₁, a₂, ⟨_, hrud.pair_mem q₁.2 q₂.2⟩,
                    h1, h2, rfl, hch, ha₁, ha₂, ht⟩,
               fun ⟨q₁, q₂, a₁, a₂, q12, h1, h2, hq12, hch, ha₁, ha₂, ht⟩ ↦
                  ⟨q₁, q₂, a₁, a₂, h1, h2, hq12 ▸ hch, ha₁, ha₂, ht⟩⟩
        have hDef : N.StDef 1 (fun xs ↦ ∃ z w : N, (xs 0).1 = ZFSet.pair z.1 w.1 ∧
            ((z.1 ∈ Sn ∧ ∃ a : N,
                ZFSet.pair z.1 a.1 ∈ e ∧ tripleCode tag0 a.1 tag0 w.1) ∨
             (z.1 ∉ Sn ∧ ∃ q D a ξ : N, q.1 ∈ Sn ∧ D.1 ∈ 𝒟 ∧
               ZFSet.pair (ZFSet.pair q.1 D.1) z.1 ∈ chD ∧
               ZFSet.pair q.1 a.1 ∈ e ∧ ZFSet.pair D.1 ξ.1 ∈ f𝒟 ∧
               tripleCode tag1 a.1 ξ.1 w.1) ∨
             (z.1 ∉ Sn ∧ ∃ q₁ q₂ a₁ a₂ : N, q₁.1 ∈ Sn ∧ q₂.1 ∈ Sn ∧
               ZFSet.pair (ZFSet.pair q₁.1 q₂.1) z.1 ∈ chC ∧
               ZFSet.pair q₁.1 a₁.1 ∈ e ∧ ZFSet.pair q₂.1 a₂.1 ∈ e ∧
               tripleCode tag2 a₁.1 a₂.1 w.1))) :=
          (StDef.ex <| StDef.ex <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
            (hBrA.relabel ![1, 0]).or <|
            (hBrB.relabel ![1, 0]).or <|
            (hBrC.relabel ![1, 0])).congr fun xs ↦ by
              simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val]
        exact hDef.sep_mem htr hcomp (hrud.prod_mem hSn1N hμN)
      have hCodeEx : ∀ {tag a b : ZFSet.{u}}, tag ∈ μ.toZFSet → a ∈ μ.toZFSet →
          b ∈ μ.toZFSet → ∃ w ∈ μ.toZFSet, tripleCode tag a b w :=
        fun {tag a b} htag ha hb ↦ by
          obtain ⟨u, habu, _⟩ := hπ.1.2 (ZFSet.pair a b) (ZFSet.pair_mem_prod.mpr ⟨ha, hb⟩)
          have huμ := (ZFSet.pair_mem_prod.mp (hπ.1.1 habu)).2
          obtain ⟨w, htuw, _⟩ :=
            hπ.1.2 (ZFSet.pair tag u) (ZFSet.pair_mem_prod.mpr ⟨htag, huμ⟩)
          exact ⟨w, (ZFSet.pair_mem_prod.mp (hπ.1.1 htuw)).2,
            ⟨u, htr.mem_of_mem hμN huμ⟩, habu, htuw⟩
      obtain ⟨e', he'N, he'Func, he'Sub⟩ :=
        hN.exists_choice_func hSn1N hμN hRstepN fun z hz ↦ by
        have hzN := htr.mem_of_mem hSn1N hz
        by_cases hzSn : z ∈ Sn
        · obtain ⟨a, hza, _⟩ := heInj.1.2 z hzSn
          have haμ := (ZFSet.pair_mem_prod.mp (heInj.1.1 hza)).2
          obtain ⟨w, hwμ, htrw⟩ := hCodeEx htag0μ haμ htag0μ
          exact ⟨w, hwμ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz, hwμ⟩,
            ⟨z, hzN⟩, ⟨w, htr.mem_of_mem hμN hwμ⟩, rfl,
            .inl ⟨hzSn, ⟨a, htr.mem_of_mem hμN haμ⟩, hza, htrw⟩⟩⟩
        · have hcases := (hSt ⟨z, hzN⟩).mp hz
          rw [hPrevSn] at hcases
          rcases hcases with
            rfl | hzSn' | ⟨_, q, D, hq, hD, hcd⟩ | ⟨_, q₁, q₂, h1, h2, hcc⟩
          · exact (hzSn honeSn).elim
          · exact (hzSn hzSn').elim
          · obtain ⟨a, hqa, _⟩ := heInj.1.2 q.1 hq
            have haμ := (ZFSet.pair_mem_prod.mp (heInj.1.1 hqa)).2
            obtain ⟨ξ, hDξ, _⟩ := hf𝒟.1.2 D.1 hD
            have hξμ := hlamsubμ (ZFSet.pair_mem_prod.mp (hf𝒟.1.1 hDξ)).2
            obtain ⟨w, hwμ, htrw⟩ := hCodeEx htag1μ haμ hξμ
            exact ⟨w, hwμ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz, hwμ⟩,
              ⟨z, hzN⟩, ⟨w, htr.mem_of_mem hμN hwμ⟩, rfl,
              .inr (.inl ⟨hzSn, q, D, ⟨a, htr.mem_of_mem hμN haμ⟩,
                ⟨ξ, htr.mem_of_mem hμN hξμ⟩, hq, hD, hcd, hqa, hDξ, htrw⟩)⟩⟩
          · obtain ⟨a₁, hq₁a₁, _⟩ := heInj.1.2 q₁.1 h1
            have ha₁μ := (ZFSet.pair_mem_prod.mp (heInj.1.1 hq₁a₁)).2
            obtain ⟨a₂, hq₂a₂, _⟩ := heInj.1.2 q₂.1 h2
            have ha₂μ := (ZFSet.pair_mem_prod.mp (heInj.1.1 hq₂a₂)).2
            obtain ⟨w, hwμ, htrw⟩ := hCodeEx htag2μ ha₁μ ha₂μ
            exact ⟨w, hwμ, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz, hwμ⟩,
              ⟨z, hzN⟩, ⟨w, htr.mem_of_mem hμN hwμ⟩, rfl,
              .inr (.inr ⟨hzSn, q₁, q₂, ⟨a₁, htr.mem_of_mem hμN ha₁μ⟩,
                ⟨a₂, htr.mem_of_mem hμN ha₂μ⟩, h1, h2, hcc, hq₁a₁,
                hq₂a₂, htrw⟩)⟩⟩
      have hCodeInj : ∀ {t₁ a₁ b₁ t₂ a₂ b₂ w : ZFSet.{u}},
          tripleCode t₁ a₁ b₁ w → tripleCode t₂ a₂ b₂ w →
          t₁ = t₂ ∧ a₁ = a₂ ∧ b₁ = b₂ := by
        rintro t₁ a₁ b₁ t₂ a₂ b₂ w ⟨u₁, h1a, h1b⟩ ⟨u₂, h2a, h2b⟩
        have ht1 := ZFSet.pair_injective (hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 h1b)).1
          _ (ZFSet.pair_mem_prod.mp (hπ.1.1 h2b)).1 w h1b h2b)
        have hab := ZFSet.pair_injective (hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 h1a)).1
          _ (ZFSet.pair_mem_prod.mp (hπ.1.1 h2a)).1 u₁ h1a (ht1.2 ▸ h2a))
        exact ⟨ht1.1, hab.1, hab.2⟩
      refine ⟨e', he'N, he'Func, fun z₁ hz₁ z₂ hz₂ w h1 h2 ↦ ?_⟩
      obtain ⟨_, z₁', w₁', hEq1, hbr1⟩ := ZFSet.mem_sep.mp (he'Sub _ _ h1)
      obtain ⟨_, z₂', w₂', hEq2, hbr2⟩ := ZFSet.mem_sep.mp (he'Sub _ _ h2)
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
      obtain ⟨rfl, hwEq⟩ := ZFSet.pair_injective hEq2
      rcases hbr1 with ⟨hz₁S, a₁, hz₁a₁, ht1⟩ |
          ⟨_, q₁, D₁, a₁, ξ₁, hq₁, hD₁, hch1, hqa₁, hDξ₁, ht1⟩ |
          ⟨_, q₁, q₂, a₁, a₂, hq₁, hq₂, hch1, hqa₁, hqa₂, ht1⟩ <;>
        rcases hbr2 with ⟨hz₂S, b₁, hz₂b₁, ht2⟩ |
          ⟨_, r₁, E₁, b₁, η₁, hr₁, hE₁, hch2, hrb₁, hEη₁, ht2⟩ |
          ⟨_, r₁, r₂, b₁, b₂, hr₁, hr₂, hch2, hrb₁, hrb₂, ht2⟩
      · obtain ⟨_, haEq, _⟩ := hCodeInj ht1 (hwEq ▸ ht2)
        exact heInj.2 _ hz₁S _ hz₂S a₁.1 hz₁a₁ (haEq ▸ hz₂b₁)
      · exact (htag01 (hCodeInj ht1 (hwEq ▸ ht2)).1).elim
      · exact (htag02 (hCodeInj ht1 (hwEq ▸ ht2)).1).elim
      · exact (htag01 (hCodeInj ht1 (hwEq ▸ ht2)).1.symm).elim
      · obtain ⟨_, haEq, hξEq⟩ := hCodeInj ht1 (hwEq ▸ ht2)
        have hqEq : q₁.1 = r₁.1 := heInj.2 _ hq₁ _ hr₁ a₁.1 hqa₁ (haEq ▸ hrb₁)
        have hDEq : D₁.1 = E₁.1 := hf𝒟.2 _ hD₁ _ hE₁ ξ₁.1 hDξ₁ (hξEq ▸ hEη₁)
        exact (hchDFunc.2 _ (ZFSet.pair_mem_prod.mpr ⟨hFsubQ _ _ hnF hq₁, hD₁⟩)).unique
          hch1 (hqEq ▸ hDEq ▸ hch2)
      · exact (htag12 (hCodeInj ht1 (hwEq ▸ ht2)).1).elim
      · exact (htag02 (hCodeInj ht1 (hwEq ▸ ht2)).1.symm).elim
      · exact (htag12 (hCodeInj ht1 (hwEq ▸ ht2)).1.symm).elim
      · obtain ⟨_, ha₁Eq, ha₂Eq⟩ := hCodeInj ht1 (hwEq ▸ ht2)
        have hq₁Eq : q₁.1 = r₁.1 := heInj.2 _ hq₁ _ hr₁ a₁.1 hqa₁ (ha₁Eq ▸ hrb₁)
        have hq₂Eq : q₂.1 = r₂.1 := heInj.2 _ hq₂ _ hr₂ a₂.1 hqa₂ (ha₂Eq ▸ hrb₂)
        exact (hchCFunc.2 _ (ZFSet.pair_mem_prod.mpr
          ⟨hFsubQ _ _ hnF hq₁, hFsubQ _ _ hnF hq₂⟩)).unique
          hch1 (hq₁Eq ▸ hq₂Eq ▸ hch2)
  -- Uniformize the family of stage injections into `ι : Qs ↪ μ` inside `N`.
  let Ptot : ZFSet.{u} := N.powersetIn (Qs.prod μ.toZFSet)
  have hPtotN : Ptot ∈ N := hZF.powersetIn_mem (hrud.prod_mem hQsN hμN)
  let Rinj : ZFSet.{u} := (Ordinal.omega0.toZFSet.prod Ptot).sep fun z ↦
    ∃ m S e : N, z = ZFSet.pair m.1 e.1 ∧ ZFSet.pair m.1 S.1 ∈ F ∧
      ZFSet.IsZFInjection S.1 μ.toZFSet e.1
  have hRinjN : Rinj ∈ N := by
    -- Under ∃ m S e μv: 0:μv, 1:e, 2:S, 3:m, 4:z
    have hDef : N.StDef 1 (fun xs ↦ ∃ m S e : N, (xs 0).1 = ZFSet.pair m.1 e.1 ∧
        ZFSet.pair m.1 S.1 ∈ F ∧ ZFSet.IsZFInjection S.1 μ.toZFSet e.1) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        (StDef.of_const_eq 0 ⟨μ.toZFSet, hμN⟩).and <|
        ((isDef_isPair htr).relabel ![3, 1, 4]).and <|
        (stDef_pairMem_const htr ⟨F, hFN⟩ 3 2).and <|
        ((isDef_isInj htr).relabel ![2, 0, 1])).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Subtype.ext_iff]
          exact ⟨fun ⟨m, S, e, hz, hmS, he⟩ ↦
              ⟨m, S, e, ⟨μ.toZFSet, hμN⟩, rfl, hz, hmS, he⟩,
            fun ⟨m, S, e, μv, hμv, hz, hmS, he⟩ ↦ ⟨m, S, e, hz, hmS, hμv ▸ he⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hωN hPtotN)
  obtain ⟨E, hEN, hEFunc, hESub⟩ := hN.exists_choice_func hωN hPtotN hRinjN fun m hm ↦ by
    obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hm
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
    obtain ⟨Sn, hSnN, hnF⟩ := hSEx n
    obtain ⟨e, heN, heInj⟩ := hStageInj n Sn hnF
    have hePtot : e ∈ Ptot := mem_powersetIn_iff.mpr ⟨fun z hz ↦ by
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (heInj.1.1 hz)
      exact ZFSet.pair_mem_prod.mpr
        ⟨ZFSet.mem_sUnion.mpr ⟨Sn, ZFSet.mem_ran_iff.mpr ⟨_, hnF⟩, ha⟩, hb⟩, heN⟩
    exact ⟨e, hePtot, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hm, hePtot⟩,
      ⟨_, htr.mem_of_mem hωN hm⟩, ⟨Sn, hSnN⟩, ⟨e, heN⟩, rfl, hnF, heInj⟩⟩
  let ι : ZFSet.{u} := (Qs.prod μ.toZFSet).sep fun p ↦
    ∃ z w m S e a : N, p = ZFSet.pair z.1 w.1 ∧
      m.1 ∈ Ordinal.omega0.toZFSet ∧ ZFSet.pair m.1 S.1 ∈ F ∧ z.1 ∈ S.1 ∧
      (∀ m' S' : N, m'.1 ∈ m.1 → ZFSet.pair m'.1 S'.1 ∈ F → z.1 ∉ S'.1) ∧
      ZFSet.pair m.1 e.1 ∈ E ∧ ZFSet.pair z.1 a.1 ∈ e.1 ∧
      ZFSet.pair (ZFSet.pair m.1 a.1) w.1 ∈ π
  have hιN : ι ∈ N := by
    -- Under ∃ z w m S e a ma: 0:ma, 1:a, 2:e, 3:S, 4:m, 5:w, 6:z, 7:p
    have hMin : N.StDef 2 (fun ys ↦
        ∀ m' S' : N, m'.1 ∈ (ys 0).1 → ZFSet.pair m'.1 S'.1 ∈ F → (ys 1).1 ∉ S'.1) :=
      (StDef.all <| StDef.all <| (StDef.of_mem 1 2).imp <|
        (stDef_pairMem_const htr ⟨F, hFN⟩ 1 0).imp (StDef.of_mem 3 0).not).congr fun ys ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hDef : N.StDef 1 (fun xs ↦ ∃ z w m S e a : N, (xs 0).1 = ZFSet.pair z.1 w.1 ∧
        m.1 ∈ Ordinal.omega0.toZFSet ∧ ZFSet.pair m.1 S.1 ∈ F ∧ z.1 ∈ S.1 ∧
        (∀ m' S' : N, m'.1 ∈ m.1 → ZFSet.pair m'.1 S'.1 ∈ F → z.1 ∉ S'.1) ∧
        ZFSet.pair m.1 e.1 ∈ E ∧ ZFSet.pair z.1 a.1 ∈ e.1 ∧
        ZFSet.pair (ZFSet.pair m.1 a.1) w.1 ∈ π) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![6, 5, 7]).and <|
        (StDef.of_mem_const 4 ⟨Ordinal.omega0.toZFSet, hωN⟩).and <|
        (stDef_pairMem_const htr ⟨F, hFN⟩ 4 3).and <|
        (StDef.of_mem 6 3).and <|
        (hMin.relabel ![4, 6]).and <|
        (stDef_pairMem_const htr ⟨E, hEN⟩ 4 2).and <|
        ((isDef_pairMem htr).relabel ![6, 1, 2]).and <|
        ((isDef_isPair htr).relabel ![4, 1, 0]).and <|
        stDef_pairMem_const htr ⟨π, hπN⟩ 0 5).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun ⟨z, w, m, S, e, a, hp, hm, hmS, hzS, hmin, hme, hza, hπm⟩ ↦
              ⟨z, w, m, S, e, a, ⟨_, hrud.pair_mem m.2 a.2⟩,
                hp, hm, hmS, hzS, hmin, hme, hza, rfl, hπm⟩,
            fun ⟨z, w, m, S, e, a, ma, hp, hm, hmS, hzS, hmin, hme, hza, hma, hπm⟩ ↦
              ⟨z, w, m, S, e, a, hp, hm, hmS, hzS, hmin, hme, hza, hma ▸ hπm⟩⟩
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hQsN hμN)
  have hESpec : ∀ m S e, ZFSet.pair m S ∈ F → ZFSet.pair m e ∈ E →
      ZFSet.IsZFInjection S μ.toZFSet e := by
    intro m S e hmS hme
    obtain ⟨_, m', S', e', hEq, hm'S', he'⟩ := ZFSet.mem_sep.mp (hESub _ _ hme)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq
    have hSEq : S = S'.1 := hFPF.2 _ _ _ hmS hm'S'
    exact hSEq ▸ he'
  have hιInj : ZFSet.IsZFInjection Qs μ.toZFSet ι := by
    classical
    refine ⟨⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩, fun z₁ hz₁ z₂ hz₂ w h1 h2 ↦ ?_⟩
    · have hSnon : ∃ n : ℕ, ∃ S,
          ZFSet.pair ((n : Ordinal.{u}).toZFSet) S ∈ F ∧ z ∈ S := by
        obtain ⟨S, hSr, hzS⟩ := ZFSet.mem_sUnion.mp hz
        obtain ⟨m, hmS⟩ := ZFSet.mem_ran_iff.mp hSr
        obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp
          (hFdom ▸ ZFSet.mem_dom_iff.mpr ⟨S, hmS⟩)
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
        exact ⟨n, S, hmS, hzS⟩
      let n₀ : ℕ := Nat.find hSnon
      obtain ⟨S₀, hn₀F, hzS₀⟩ := Nat.find_spec hSnon
      have hn₀ω : (n₀ : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n₀)
      obtain ⟨e₀, hn₀e₀, _⟩ := hEFunc.2 _ hn₀ω
      have he₀Inj := hESpec _ S₀ e₀ hn₀F hn₀e₀
      obtain ⟨a₀, hza₀, _⟩ := he₀Inj.1.2 z hzS₀
      have ha₀μ := (ZFSet.pair_mem_prod.mp (he₀Inj.1.1 hza₀)).2
      obtain ⟨w₀, hw₀π, _⟩ := hπ.1.2 (ZFSet.pair (n₀ : Ordinal.{u}).toZFSet a₀)
        (ZFSet.pair_mem_prod.mpr ⟨hωsubμ hn₀ω, ha₀μ⟩)
      have hw₀μ := (ZFSet.pair_mem_prod.mp (hπ.1.1 hw₀π)).2
      have hmin₀ : ∀ m' S' : N, m'.1 ∈ (n₀ : Ordinal.{u}).toZFSet →
          ZFSet.pair m'.1 S'.1 ∈ F → z ∉ S'.1 := by
        intro m' S' hm' hm'F hzS'
        obtain ⟨α, hαlt, hαEq⟩ := Ordinal.mem_toZFSet_iff.mp hm'
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp (hαlt.trans (Ordinal.natCast_lt_omega0 n₀))
        exact Nat.find_min hSnon (Nat.cast_lt.mp hαlt) ⟨S'.1, hαEq ▸ hm'F, hzS'⟩
      refine ⟨w₀, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hz, hw₀μ⟩,
          ⟨z, htr.mem_of_mem hQsN hz⟩, ⟨w₀, htr.mem_of_mem hμN hw₀μ⟩,
          ⟨_, htr.mem_of_mem hωN hn₀ω⟩,
          ⟨S₀, pair_right_mem htr (htr.mem_of_mem hFN hn₀F)⟩,
          ⟨e₀, pair_right_mem htr (htr.mem_of_mem hEN hn₀e₀)⟩,
          ⟨a₀, htr.mem_of_mem hμN ha₀μ⟩, rfl, hn₀ω, hn₀F, hzS₀, hmin₀, hn₀e₀,
          hza₀, hw₀π⟩,
        fun w hw ↦ ?_⟩
      obtain ⟨_, z', w', m', S', e', a', hEq, hm'ω, hm'F, hzS', hmin', hm'e', hza', hπ'⟩ :=
        ZFSet.mem_sep.mp hw
      obtain ⟨hzEq, hwEq⟩ := ZFSet.pair_injective hEq
      obtain ⟨α', hα'ω, hm'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hm'ω
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hα'ω
      have hkEq : k = n₀ := by
        rcases lt_trichotomy k n₀ with hlt | rfl | hgt
        · exact (hmin₀ m' S'
            (hm'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt)) hm'F
            (hzEq ▸ hzS')).elim
        · rfl
        · exact (hmin' ⟨_, htr.mem_of_mem hωN hn₀ω⟩
            ⟨S₀, pair_right_mem htr (htr.mem_of_mem hFN hn₀F)⟩
            (hm'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hgt)) hn₀F
            (hzEq.symm ▸ hzS₀)).elim
      subst hkEq
      have hmEq : m'.1 = (n₀ : Ordinal.{u}).toZFSet := hm'Eq.symm
      have heEq : e'.1 = e₀ := (hEFunc.2 _ hn₀ω).unique (hmEq ▸ hm'e') hn₀e₀
      have haEq : a'.1 = a₀ := (he₀Inj.1.2 z hzS₀).unique (heEq ▸ hzEq ▸ hza') hza₀
      have hw'Eq : w'.1 = w₀ :=
        (hπ.1.2 _ (ZFSet.pair_mem_prod.mpr ⟨hωsubμ hn₀ω, ha₀μ⟩)).unique
          (hmEq ▸ haEq ▸ hπ') hw₀π
      exact hwEq.trans hw'Eq
    · obtain ⟨_, z₁', w₁', m₁, S₁, e₁, a₁, hEq1, hm₁ω, hm₁F, hz₁S₁, _, hm₁e₁,
          hza₁, hπ1⟩ := ZFSet.mem_sep.mp h1
      obtain ⟨_, z₂', w₂', m₂, S₂, e₂, a₂, hEq2, _, hm₂F, hz₂S₂, _, hm₂e₂,
          hza₂, hπ2⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq1
      obtain ⟨rfl, hwEq⟩ := ZFSet.pair_injective hEq2
      have hma := ZFSet.pair_injective (hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hπ1)).1
        _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hπ2)).1 w₁'.1 hπ1 (hwEq ▸ hπ2))
      have heEq : e₁.1 = e₂.1 := (hEFunc.2 _ hm₁ω).unique hm₁e₁ (hma.1 ▸ hm₂e₂)
      have hSEq : S₁.1 = S₂.1 := hFPF.2 _ _ _ hm₁F (hma.1 ▸ hm₂F)
      exact (hESpec _ _ _ hm₁F hm₁e₁).2 _ hz₁S₁ _ (hSEq ▸ hz₂S₂) a₁.1 hza₁
        (heEq ▸ hma.2 ▸ hza₂)
  -- Step 4: Biject `θ₀ ≤ μ` onto `Qs` sending `∅ ↦ oneQ`, and transport `(leQ, 𝒟)`.
  obtain ⟨θ₀, hθ₀C, b₀, hb₀N, hb₀Bij⟩ := hN.exists_isInnerModelCardinal_bij hQsN
  have hθ₀N : θ₀.toZFSet ∈ N := hθ₀C.1
  have hθ₀le : θ₀ ≤ μ := not_lt.mp fun hlt ↦
    hZF.stNot_exists_isZFInjection_of_isInnerModelCrdnal hθ₀C hlt
      ⟨ZFSet.funcComp θ₀.toZFSet μ.toZFSet b₀ ι,
        hZF.funcComp_mem hθ₀N hQsN hμN hb₀N hιN hb₀Bij.1.1,
        ZFSet.isZFInjection_funcComp hb₀Bij.isZFInjection hιInj⟩
  have h0θ₀ : (∅ : ZFSet.{u}) ∈ θ₀.toZFSet := by
    obtain ⟨a₀, ha₀θ, _⟩ := hb₀Bij.2.2 oneQ honeQs
    obtain ⟨γ, hγθ, _⟩ := Ordinal.mem_toZFSet_iff.mp ha₀θ
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr ((zero_le : (0 : Ordinal.{u}) ≤ γ).trans_lt hγθ)
  -- Swap `∅` and `b₀⁻¹(oneQ)` so `pair ∅ oneQ ∈ b`.
  obtain ⟨x0, h0x0, hx0uniq⟩ := hb₀Bij.1.2 ∅ h0θ₀
  have hx0Qs : x0 ∈ Qs := (ZFSet.pair_mem_prod.mp (hb₀Bij.1.1 h0x0)).2
  obtain ⟨a0, ha0θ, ha0one⟩ := hb₀Bij.2.2 oneQ honeQs
  obtain ⟨b, hbN, hbBij, h0one⟩ : ∃ b ∈ N, ZFSet.IsZFBijection θ₀.toZFSet Qs b ∧
      ZFSet.pair ∅ oneQ ∈ b := by
    by_cases ha : a0 = ∅
    · exact ⟨b₀, hb₀N, hb₀Bij, ha ▸ ha0one⟩
    · have hx0ne : x0 ≠ oneQ := fun h ↦
        ha (hb₀Bij.2.1 a0 ha0θ ∅ h0θ₀ oneQ ha0one (h ▸ h0x0))
      have ha0N := htr.mem_of_mem hθ₀N ha0θ
      have hx0N := htr.mem_of_mem hQsN hx0Qs
      let base := b₀.sep fun z ↦ z ≠ ZFSet.pair ∅ x0 ∧ z ≠ ZFSet.pair a0 oneQ
      have hbaseN : base ∈ N :=
        (((StDef.of_const_eq 0 ⟨ZFSet.pair ∅ x0, hrud.pair_mem h0N hx0N⟩).not).and
          ((StDef.of_const_eq 0 ⟨ZFSet.pair a0 oneQ, hrud.pair_mem ha0N honeQM⟩).not)).congr
          (fun _ ↦ by simp only [Subtype.ext_iff]) |>.sep_mem htr hcomp hb₀N
      let b := insert (ZFSet.pair ∅ oneQ) (insert (ZFSet.pair a0 x0) base)
      have hbN : b ∈ N := hrud.insert_mem (hrud.pair_mem h0N honeQM)
        (hrud.insert_mem (hrud.pair_mem ha0N hx0N) hbaseN)
      have hbPair : ∀ a x, ZFSet.pair a x ∈ b ↔
          (a = ∅ ∧ x = oneQ) ∨ (a = a0 ∧ x = x0) ∨
          (ZFSet.pair a x ∈ b₀ ∧ a ≠ ∅ ∧ a ≠ a0) := fun a x ↦ by
        simp only [b, base, ZFSet.mem_insert_iff, ZFSet.mem_sep, ne_eq, ZFSet.pair_inj]
        refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with h1 | h2 | ⟨hb0, hne1, hne2⟩
          · exact .inl h1
          · exact .inr (.inl h2)
          · refine .inr (.inr ⟨hb0, fun h0 ↦ hne1 ⟨h0, hx0uniq x (h0 ▸ hb0)⟩,
              fun ha' ↦ hne2 ⟨ha', (hb₀Bij.1.2 a0 ha0θ).unique (ha' ▸ hb0) ha0one⟩⟩)
        · rcases h with h1 | h2 | ⟨hb0, hne0, hnea⟩
          · exact .inl h1
          · exact .inr (.inl h2)
          · exact .inr (.inr ⟨hb0, fun h ↦ hne0 h.1, fun h ↦ hnea h.1⟩)
      refine ⟨b, hbN, ⟨⟨fun z hz ↦ ?_, fun a ha' ↦ ?_⟩,
          fun a₁ ha₁ a₂ ha₂ x h1 h2 ↦ ?_, fun x hx ↦ ?_⟩,
          (hbPair ∅ oneQ).mpr (.inl ⟨rfl, rfl⟩)⟩
      · simp only [b, base, ZFSet.mem_insert_iff, ZFSet.mem_sep] at hz
        rcases hz with rfl | rfl | ⟨hb0, _⟩
        · exact ZFSet.pair_mem_prod.mpr ⟨h0θ₀, honeQs⟩
        · exact ZFSet.pair_mem_prod.mpr ⟨ha0θ, hx0Qs⟩
        · exact hb₀Bij.1.1 hb0
      · by_cases h0 : a = ∅
        · refine ⟨oneQ, (hbPair a oneQ).mpr (.inl ⟨h0, rfl⟩), fun x hx ↦ ?_⟩
          rcases (hbPair a x).mp hx with ⟨_, rfl⟩ | ⟨hEq, _⟩ | ⟨_, hne, _⟩
          · rfl
          · exact (ha (hEq.symm.trans h0)).elim
          · exact (hne h0).elim
        · by_cases ha'0 : a = a0
          · refine ⟨x0, (hbPair a x0).mpr (.inr (.inl ⟨ha'0, rfl⟩)), fun x hx ↦ ?_⟩
            rcases (hbPair a x).mp hx with ⟨hEq, _⟩ | ⟨_, rfl⟩ | ⟨_, _, hne⟩
            · exact (ha (ha'0.symm.trans hEq)).elim
            · rfl
            · exact (hne ha'0).elim
          · obtain ⟨x, hax, huniq⟩ := hb₀Bij.1.2 a ha'
            refine ⟨x, (hbPair a x).mpr (.inr (.inr ⟨hax, h0, ha'0⟩)), fun y hy ↦ ?_⟩
            rcases (hbPair a y).mp hy with ⟨hEq, _⟩ | ⟨hEq, _⟩ | ⟨hay, _, _⟩
            · exact (h0 hEq).elim
            · exact (ha'0 hEq).elim
            · exact huniq y hay
      · rcases (hbPair a₁ x).mp h1 with
            ⟨rfl, hx1⟩ | ⟨rfl, hx1⟩ | ⟨h1', hne10, hne1a⟩ <;>
          rcases (hbPair a₂ x).mp h2 with
            ⟨rfl, hx2⟩ | ⟨rfl, hx2⟩ | ⟨h2', hne20, hne2a⟩
        · rfl
        · exact (hx0ne (hx2.symm.trans hx1)).elim
        · exact (hne2a (hb₀Bij.2.1 a₂ ha₂ a0 ha0θ oneQ (hx1 ▸ h2') ha0one)).elim
        · exact (hx0ne (hx1.symm.trans hx2)).elim
        · rfl
        · exact (hne20 (hb₀Bij.2.1 a₂ ha₂ ∅ h0θ₀ x0 (hx1 ▸ h2') h0x0)).elim
        · exact (hne1a (hb₀Bij.2.1 a₁ ha₁ a0 ha0θ oneQ (hx2 ▸ h1') ha0one)).elim
        · exact (hne10 (hb₀Bij.2.1 a₁ ha₁ ∅ h0θ₀ x0 (hx2 ▸ h1') h0x0)).elim
        · exact hb₀Bij.2.1 a₁ ha₁ a₂ ha₂ x h1' h2'
      · by_cases hx1 : x = oneQ
        · exact ⟨∅, h0θ₀, (hbPair ∅ x).mpr (.inl ⟨rfl, hx1⟩)⟩
        · by_cases hx2 : x = x0
          · exact ⟨a0, ha0θ, (hbPair a0 x).mpr (.inr (.inl ⟨rfl, hx2⟩))⟩
          · obtain ⟨a, haθ, hax⟩ := hb₀Bij.2.2 x hx
            have ha0ne : a ≠ ∅ := fun h ↦ hx2 (hx0uniq x (h ▸ hax))
            have haane : a ≠ a0 := fun h ↦
              hx1 ((hb₀Bij.1.2 a0 ha0θ).unique (h ▸ hax) ha0one)
            exact ⟨a, haθ, (hbPair a x).mpr (.inr (.inr ⟨hax, ha0ne, haane⟩))⟩
  -- Build `leQs` and prove `N.HasModelCCC Qs leQs oneQ`.
  let leQs : ZFSet.{u} := (Qs.prod Qs).sep fun z ↦ z ∈ leQ
  have hleQsN : leQs ∈ N :=
    (StDef.of_mem_const 0 ⟨leQ, hleQM⟩).sep_mem htr hcomp (hrud.prod_mem hQsN hQsN)
  have hQsPos : ZFSet.IsZFForcingPoset Qs leQs oneQ :=
    ⟨honeQs, ZFSet.sep_subset,
     fun p hp ↦ ZFSet.mem_sep.mpr
       ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hp⟩, hQpos.2.2.1 p (hQssub hp)⟩,
     fun p hp q hq r hr hpq hqr ↦ ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hr⟩,
       hQpos.2.2.2.1 p (hQssub hp) q (hQssub hq) r (hQssub hr)
         (ZFSet.mem_sep.mp hpq).2 (ZFSet.mem_sep.mp hqr).2⟩,
     fun p hp ↦ ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, honeQs⟩,
       hQpos.2.2.2.2 p (hQssub hp)⟩⟩
  have hQsCCC : N.HasModelCCC Qs leQs oneQ := by
    rw [hN.hasModelCCC_iff_countable]
    refine ⟨hQsPos, hQsN, hleQsN, honeQM, fun A hAN hAsub hAanti ↦
      (hN.hasModelCCC_iff_countable.mp hCCC).2.2.2.2 A hAN (hAsub.trans hQssub) ?_⟩
    rintro p hp q hq hne ⟨s, hsQ, hsp, hsq⟩
    obtain ⟨r, hcr, _⟩ := hchCFunc.2 (ZFSet.pair p q)
      (ZFSet.pair_mem_prod.mpr ⟨hQssub (hAsub hp), hQssub (hAsub hq)⟩)
    have hrQs : r ∈ Qs := hQsChC p (hAsub hp) q (hAsub hq) r hcr
    have ⟨hrp, hrq⟩ := hchCSpec p q r hcr ⟨s, hsQ, hsp, hsq⟩
    exact hAanti p hp q hq hne ⟨r, hrQs,
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hrQs, hAsub hp⟩, hrp⟩,
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hrQs, hAsub hq⟩, hrq⟩⟩
  -- Transport `leQs` across `b⁻¹ : Qs ≃ θ₀` to get `le₀` on `θ₀`.
  let le₀ : ZFSet.{u} := (θ₀.toZFSet.prod θ₀.toZFSet).sep fun z ↦
    ∃ a₁ a₂ x₁ x₂ : N, z = ZFSet.pair a₁.1 a₂.1 ∧
      ZFSet.pair a₁.1 x₁.1 ∈ b ∧ ZFSet.pair a₂.1 x₂.1 ∈ b ∧
      ZFSet.pair x₁.1 x₂.1 ∈ leQ
  have hle₀N : le₀ ∈ N := by
    -- Under ∃ a₁ a₂ x₁ x₂: 0:x₂, 1:x₁, 2:a₂, 3:a₁, 4:z
    have hDef : N.StDef 1 (fun xs ↦ ∃ a₁ a₂ x₁ x₂ : N,
        (xs 0).1 = ZFSet.pair a₁.1 a₂.1 ∧
        ZFSet.pair a₁.1 x₁.1 ∈ b ∧ ZFSet.pair a₂.1 x₂.1 ∈ b ∧
        ZFSet.pair x₁.1 x₂.1 ∈ leQ) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![3, 2, 4]).and <|
        (stDef_pairMem_const htr ⟨b, hbN⟩ 3 1).and <|
        (stDef_pairMem_const htr ⟨b, hbN⟩ 2 0).and <|
        stDef_pairMem_const htr ⟨leQ, hleQM⟩ 1 0).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hθ₀N hθ₀N)
  have hle₀Iff : ∀ a₁ a₂ x₁ x₂, ZFSet.pair a₁ x₁ ∈ b → ZFSet.pair a₂ x₂ ∈ b →
      (ZFSet.pair a₁ a₂ ∈ le₀ ↔ ZFSet.pair x₁ x₂ ∈ leQ) :=
    fun a₁ a₂ x₁ x₂ h1 h2 ↦ by
      have ha₁ := (ZFSet.pair_mem_prod.mp (hbBij.1.1 h1)).1
      have ha₂ := (ZFSet.pair_mem_prod.mp (hbBij.1.1 h2)).1
      rw [ZFSet.mem_sep]
      refine ⟨fun ⟨_, a₁', a₂', x₁', x₂', hEq, h1', h2', hle⟩ ↦ ?_, fun hle ↦
        ⟨ZFSet.pair_mem_prod.mpr ⟨ha₁, ha₂⟩,
          ⟨a₁, htr.mem_of_mem hθ₀N ha₁⟩, ⟨a₂, htr.mem_of_mem hθ₀N ha₂⟩,
          ⟨x₁, pair_right_mem htr (htr.mem_of_mem hbN h1)⟩,
          ⟨x₂, pair_right_mem htr (htr.mem_of_mem hbN h2)⟩, rfl, h1, h2, hle⟩⟩
      obtain ⟨hEq1, hEq2⟩ := ZFSet.pair_injective hEq
      have hx₁ : x₁'.1 = x₁ := (hbBij.1.2 a₁ ha₁).unique (hEq1 ▸ h1') h1
      have hx₂ : x₂'.1 = x₂ := (hbBij.1.2 a₂ ha₂).unique (hEq2 ▸ h2') h2
      rwa [← hx₁, ← hx₂]
  have hθ₀Pos : ZFSet.IsZFForcingPoset θ₀.toZFSet le₀ ∅ := by
    refine ⟨h0θ₀, ZFSet.sep_subset, fun a ha ↦ ?_,
      fun a ha c hc d hd hac hcd ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨x, hax, _⟩ := hbBij.1.2 a ha
      exact (hle₀Iff a a x x hax hax).mpr
        (hQpos.2.2.1 x (hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hax)).2))
    · obtain ⟨xa, hxa, _⟩ := hbBij.1.2 a ha
      obtain ⟨xc, hxc, _⟩ := hbBij.1.2 c hc
      obtain ⟨xd, hxd, _⟩ := hbBij.1.2 d hd
      exact (hle₀Iff a d xa xd hxa hxd).mpr
        (hQpos.2.2.2.1 xa (hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hxa)).2)
          xc (hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hxc)).2)
          xd (hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hxd)).2)
          ((hle₀Iff a c xa xc hxa hxc).mp hac) ((hle₀Iff c d xc xd hxc hxd).mp hcd))
    · obtain ⟨x, hax, _⟩ := hbBij.1.2 a ha
      exact (hle₀Iff a ∅ x oneQ hax h0one).mpr
        (hQpos.2.2.2.2 x (hQssub (ZFSet.pair_mem_prod.mp (hbBij.1.1 hax)).2))
  have hθ₀CCC : N.HasModelCCC θ₀.toZFSet le₀ ∅ :=
    hasModelCCC_of_orderIso hN hQsCCC hθ₀Pos hθ₀N hle₀N h0N
      (hZF.funcInv_mem hθ₀N hQsN hbN) (ZFSet.isZFBijection_funcInv hbBij)
      fun x₁ x₂ a₁ a₂ h1 h2 ↦ by
        have hb1 := (ZFSet.pair_mem_funcInv_iff.mp h1).2.2
        have hb2 := (ZFSet.pair_mem_funcInv_iff.mp h2).2.2
        have hx1 := (ZFSet.pair_mem_prod.mp (hbBij.1.1 hb1)).2
        have hx2 := (ZFSet.pair_mem_prod.mp (hbBij.1.1 hb2)).2
        rw [ZFSet.mem_sep, hle₀Iff a₁ a₂ x₁ x₂ hb1 hb2]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨ZFSet.pair_mem_prod.mpr ⟨hx1, hx2⟩, h⟩⟩
  -- Build `Dcode ⊆ lam × θ₀` coding the dense sets in `𝒟`.
  let Dcode : ZFSet.{u} := (lam.toZFSet.prod θ₀.toZFSet).sep fun z ↦
    ∃ ξ q D x : N, z = ZFSet.pair ξ.1 q.1 ∧
      ZFSet.pair D.1 ξ.1 ∈ f𝒟 ∧ ZFSet.pair q.1 x.1 ∈ b ∧ x.1 ∈ D.1
  have hDcodeN : Dcode ∈ N := by
    -- Under ∃ ξ q D x: 0:x, 1:D, 2:q, 3:ξ, 4:z
    have hDef : N.StDef 1 (fun xs ↦ ∃ ξ q D x : N, (xs 0).1 = ZFSet.pair ξ.1 q.1 ∧
        ZFSet.pair D.1 ξ.1 ∈ f𝒟 ∧ ZFSet.pair q.1 x.1 ∈ b ∧ x.1 ∈ D.1) :=
      (StDef.ex <| StDef.ex <| StDef.ex <| StDef.ex <|
        ((isDef_isPair htr).relabel ![3, 2, 4]).and <|
        (stDef_pairMem_const htr ⟨f𝒟, hf𝒟M⟩ 1 3).and <|
        (stDef_pairMem_const htr ⟨b, hbN⟩ 2 0).and <|
        StDef.of_mem 0 1).congr fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
    exact hDef.sep_mem htr hcomp (hrud.prod_mem hlamN hθ₀N)
  refine ⟨θ₀, hθ₀C, hθ₀le, h0θ₀, Qs, le₀, b, Dcode,
    hQsN, hQssub, honeQs, hle₀N, hbN, hDcodeN, hθ₀CCC, hbBij, h0one, hle₀Iff,
    ZFSet.sep_subset, fun D hD ξ hDξ ↦
      ⟨⟨ZFSet.sep_subset, fun q hq ↦ ?_⟩, fun q hq hξq x hqx ↦ ?_⟩⟩
  · obtain ⟨x, hqx, _⟩ := hbBij.1.2 q hq
    have hxQs := (ZFSet.pair_mem_prod.mp (hbBij.1.1 hqx)).2
    obtain ⟨d, hcd, _⟩ := hchDFunc.2 (ZFSet.pair x D)
      (ZFSet.pair_mem_prod.mpr ⟨hQssub hxQs, hD⟩)
    have hdQs : d ∈ Qs := hQsChD x hxQs D hD d hcd
    have ⟨hdD, hdx⟩ := hchDSpec x D d hcd
    obtain ⟨q', hq'θ, hq'd⟩ := hbBij.2.2 d hdQs
    have hξlam := (ZFSet.pair_mem_prod.mp (hf𝒟.1.1 hDξ)).2
    refine ⟨q', ZFSet.mem_sep.mpr ⟨hq'θ, ZFSet.mem_sep.mpr
        ⟨ZFSet.pair_mem_prod.mpr ⟨hξlam, hq'θ⟩,
         ⟨ξ, htr.mem_of_mem hlamN hξlam⟩, ⟨q', htr.mem_of_mem hθ₀N hq'θ⟩,
         ⟨D, htr.mem_of_mem h𝒟M hD⟩, ⟨d, htr.mem_of_mem hQsN hdQs⟩,
         rfl, hDξ, hq'd, hdD⟩⟩,
      (hle₀Iff q' q d x hq'd hqx).mpr hdx⟩
  · obtain ⟨_, ξ', q', D', x', hEq, hD'ξ, hq'x', hx'D'⟩ := ZFSet.mem_sep.mp hξq
    obtain ⟨hξEq, hqEq⟩ := ZFSet.pair_injective hEq
    have hD'𝒟 := (ZFSet.pair_mem_prod.mp (hf𝒟.1.1 hD'ξ)).1
    have hDEq : D'.1 = D := hf𝒟.2 D'.1 hD'𝒟 D hD ξ (hξEq ▸ hD'ξ) hDξ
    have hxEq : x'.1 = x := (hbBij.1.2 q hq).unique (hqEq ▸ hq'x') hqx
    rwa [← hDEq, ← hxEq]

end IteratedClosure

end ZFClass
