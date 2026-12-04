module

public import PaperLib.SetTheory.FineStructureDeterminacy.SharpFactorization

/-!
# Uncountable Silver Indiscernibles for $L[x]$ from $x^\#$

Iterates the Gaifman–Kunen generator embedding $i : L[x] \to L[x]$ along the Kunen decreasing
chain $X_{\alpha + 1} = \mathrm{ran}(\pi_\alpha \circ i)$, $X_\lambda = \bigcap_{\beta < \lambda}
X_\beta$ for $\alpha < \omega_1$, establishes the semigroup identity
$\pi_{\alpha + \beta} = \pi_\alpha \circ \pi_\beta$, and proves full $n$-tuple
$\mathcal{L}_{\in}$-indiscernibility of $\{\pi_\alpha(\kappa) \mid \alpha < \omega_1\}$ over all
parameters in $L[x]$ that are subsets of $V_\omega$ together with a regular fixed ordinal $\mu$.

## Main declarations
* `Descriptive.GoodCard`, `Descriptive.exists_goodCard_gt`, `Descriptive.GoodCard.embOrd_ord`.
* `Descriptive.KunenGood`, `Descriptive.kunenStep`, `Descriptive.kunenClass`.
* `Descriptive.exists_sharp_indiscernibles`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Order Ordinal Cardinal
open ZFSet ZFClass

namespace Descriptive

section KunenChain

variable {a : ZFSet.{u}}

/-- A regular cardinal `ν > succ κ.card` closed under `embOrd i`. -/
def GoodCard (i : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (κ : Ordinal.{u})
    (ν : Cardinal.{u}) : Prop :=
  ν.IsRegular ∧ Order.succ κ.card < ν ∧ ∀ δ < ν.ord, embOrd i δ < ν.ord

private lemma aleph_one_eq : Cardinal.aleph (1 : Ordinal.{u}) = Order.succ (ℵ₀ : Cardinal.{u}) :=
  Cardinal.succ_aleph0.symm

private lemma one_le_of_pos {γ : Ordinal.{u}} (h : 0 < γ) : (1 : Ordinal.{u}) ≤ γ := by
  have h1 : Order.succ (0 : Ordinal.{u}) = 1 := by simp
  rw [← h1]
  exact Order.succ_le_iff.mpr h

private lemma le_add_left_ord (α β : Ordinal.{u}) : β ≤ α + β := by
  simp

/-- Above any cardinal `θ`, there exists a regular cardinal `ν > θ` satisfying `GoodCard i κ ν`. -/
lemma exists_goodCard_gt {i : Language.set.ElementaryEmbedding (LClass a) (LClass a)}
    {κ : Ordinal.{u}} (hωκ : Ordinal.omega0 < κ)
    (hcard : ∀ δ : Ordinal.{u}, (embOrd i δ).card ≤ (δ.card + 1) ^ κ.card)
    (θ : Cardinal.{u}) :
    ∃ ν : Cardinal.{u}, GoodCard i κ ν ∧ θ < ν := by
  have hκ0 : (ℵ₀ : Cardinal.{u}) ≤ κ.card := Ordinal.aleph0_le_card.mpr hωκ.le
  let c0 : Cardinal.{u} := max (Order.succ κ.card) θ
  have hc0_inf : (ℵ₀ : Cardinal.{u}) ≤ c0 :=
    hκ0.trans ((Order.le_succ κ.card).trans (le_max_left _ _))
  have hκ1 : (1 : Cardinal.{u}) ≤ κ.card := Cardinal.one_le_aleph0.trans hκ0
  have hc0_le_pow : c0 ≤ c0 ^ κ.card := by
    calc c0 = c0 ^ (1 : Cardinal.{u}) := (Cardinal.power_one c0).symm
      _ ≤ c0 ^ κ.card := Cardinal.power_le_power_left
          (ne_of_gt (Cardinal.aleph0_pos.trans_le hc0_inf)) hκ1
  let ν : Cardinal.{u} := Order.succ (c0 ^ κ.card)
  have hpow_inf : (ℵ₀ : Cardinal.{u}) ≤ c0 ^ κ.card := hc0_inf.trans hc0_le_pow
  refine ⟨ν, ⟨Cardinal.isRegular_succ hpow_inf,
    (le_max_left _ _).trans_lt (hc0_le_pow.trans_lt (Order.lt_succ _)), fun δ hδ ↦ ?_⟩,
    (le_max_right _ _).trans_lt (hc0_le_pow.trans_lt (Order.lt_succ _))⟩
  rw [Cardinal.lt_ord] at hδ ⊢
  have hδle : δ.card ≤ c0 ^ κ.card := Order.lt_succ_iff.mp hδ
  have hadd : δ.card + 1 ≤ c0 ^ κ.card := by
    calc δ.card + 1 ≤ c0 ^ κ.card + 1 := add_le_add_left hδle 1
      _ = c0 ^ κ.card := Cardinal.add_eq_left hpow_inf (Cardinal.one_le_aleph0.trans hpow_inf)
  have h1 := (hcard δ).trans (Cardinal.power_le_power_right hadd)
  rw [← Cardinal.power_mul, Cardinal.mul_eq_self hκ0] at h1
  exact h1.trans_lt (Order.lt_succ _)

/-- Every good cardinal `ν` has its initial ordinal `ν.ord` fixed by `embOrd i`. -/
lemma GoodCard.embOrd_ord {i : Language.set.ElementaryEmbedding (LClass a) (LClass a)}
    {κ : Ordinal.{u}}
    (hfp : ∀ γ : Ordinal.{u}, κ.card < γ.cof → (∀ δ < γ, embOrd i δ < γ) → embOrd i γ = γ)
    {ν : Cardinal.{u}} (hν : GoodCard i κ ν) :
    embOrd i ν.ord = ν.ord :=
  hfp ν.ord (hν.1.cof_ord.symm ▸ (Order.lt_succ κ.card).trans hν.2.1) hν.2.2

/-- Induction invariant for classes in the Kunen decreasing chain below `ω₁`. -/
structure KunenGood (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (i : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (κ : Ordinal.{u}) (X : ZFClass.{u}) : Prop where
  /-- `X` is an $\mathcal{L}_{\in}$-elementary submodel of `LClass a`. -/
  elem : IsElemSubmodel X (LClass a)
  /-- The parameter `a` belongs to `X`. -/
  mem_a : a ∈ X
  /-- `X` contains arbitrarily large ordinals. -/
  unb : ∀ θ : Ordinal.{u}, ∃ β ≥ θ, β.toZFSet ∈ X
  /-- The inverse collapse embedding maps ordinals `< ν.ord` below `ν.ord` for every good `ν`. -/
  lt_good : ∀ ν : Cardinal.{u}, GoodCard i κ ν →
    ∀ δ < ν.ord, embOrd (invCollapseEmb haL haV elem mem_a unb) δ < ν.ord
  /-- The inverse collapse embedding fixes `ν.ord` for every good cardinal `ν`. -/
  fix_good : ∀ ν : Cardinal.{u}, GoodCard i κ ν →
    embOrd (invCollapseEmb haL haV elem mem_a unb) ν.ord = ν.ord
  /-- For every good cardinal `ν`, there is a club in `ν.ord` whose cofinality-`κ⁺` points are
  fixed by the inverse collapse embedding. -/
  club_fix : ∀ ν : Cardinal.{u}, GoodCard i κ ν →
    ∃ C : Set Ordinal.{u}, IsOrdClub ν.ord C ∧
      ∀ γ ∈ C, γ.cof = Order.succ κ.card →
        embOrd (invCollapseEmb haL haV elem mem_a unb) γ = γ

private lemma kunenGood_LClass (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (i : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (κ : Ordinal.{u}) :
    KunenGood haL haV i κ (LClass a) := by
  have helem : IsElemSubmodel (LClass a) (LClass a) := isElemSubmodel_refl _
  have hunb : ∀ θ : Ordinal.{u}, ∃ β ≥ θ, β.toZFSet ∈ LClass a := fun θ ↦
    ⟨θ, le_rfl, toZFSet_mem_relConstructibleClass _ θ⟩
  have hrefl : invCollapseEmb haL haV helem haL hunb =
      ElementaryEmbedding.refl Language.set (LClass a) :=
    invCollapseEmb_unique haL haV helem haL hunb embRange_refl
  exact
    { elem := helem
      mem_a := haL
      unb := hunb
      lt_good := fun _ _ δ hδ ↦ by rwa [hrefl, embOrd_refl]
      fix_good := fun _ _ ↦ by rw [hrefl, embOrd_refl]
      club_fix := fun ν _ ↦ ⟨Set.Iio ν.ord, isOrdClub_Iio ν.ord, fun γ _ _ ↦ by
        rw [hrefl, embOrd_refl]⟩ }

private lemma kunenGood_step (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    {i : Language.set.ElementaryEmbedding (LClass a) (LClass a)} {κ : Ordinal.{u}}
    (hωκ : Ordinal.omega0 < κ)
    (hfp : ∀ γ : Ordinal.{u}, κ.card < γ.cof → (∀ δ < γ, embOrd i δ < γ) → embOrd i γ = γ)
    {X : ZFClass.{u}} (hX : KunenGood haL haV i κ X) :
    KunenGood haL haV i κ
      (embRange ((invCollapseEmb haL haV hX.elem hX.mem_a hX.unb).comp i)) := by
  let π := invCollapseEmb haL haV hX.elem hX.mem_a hX.unb
  let e := π.comp i
  let Y := embRange e
  have helem : IsElemSubmodel Y (LClass a) := isElemSubmodel_embRange e
  have haY : a ∈ Y := by
    refine ⟨⟨a, haL⟩, ?_⟩
    exact emb_eq_self_of_subset_vonNeumann_omega0 e haV haL
  have hunb : ∀ θ : Ordinal.{u}, ∃ β ≥ θ, β.toZFSet ∈ Y := fun θ ↦
    ⟨embOrd e θ, le_embOrd e θ, (toZFSet_embOrd e θ).symm ▸
      ⟨⟨θ.toZFSet, toZFSet_mem_relConstructibleClass _ θ⟩, rfl⟩⟩
  have hπY : invCollapseEmb haL haV helem haY hunb = e :=
    invCollapseEmb_unique haL haV helem haY hunb rfl
  have hτ0 : (ℵ₀ : Cardinal.{u}) < Order.succ κ.card :=
    (Ordinal.aleph0_le_card.mpr hωκ.le).trans_lt (Order.lt_succ κ.card)
  exact
    { elem := helem
      mem_a := haY
      unb := hunb
      lt_good := fun ν hν δ hδ ↦ by
        rw [hπY, embOrd_comp]
        exact hX.lt_good ν hν (embOrd i δ) (hν.2.2 δ hδ)
      fix_good := fun ν hν ↦ by
        rw [hπY, embOrd_comp, hν.embOrd_ord hfp, hX.fix_good ν hν]
      club_fix := fun ν hν ↦ by
        obtain ⟨C₁, hC₁, hfix₁⟩ := hX.club_fix ν hν
        have hν0 : (ℵ₀ : Cardinal.{u}) < ν := hτ0.trans hν.2.1
        let C₂ := {γ : Ordinal.{u} | γ < ν.ord ∧ ∀ δ < γ, embOrd i δ < γ}
        have hC₂ : IsOrdClub ν.ord C₂ := isOrdClub_closurePoints hν.1 hν0 hν.2.2
        refine ⟨C₁ ∩ C₂, isOrdClub_inter hν.1 hν0 hC₁ hC₂, fun γ ⟨hγ1, hγ2⟩ hcof ↦ ?_⟩
        rw [hπY, embOrd_comp]
        have hiγ : embOrd i γ = γ :=
          hfp γ (hcof.symm ▸ Order.lt_succ κ.card) hγ2.2
        rw [hiγ, hfix₁ γ hγ1 hcof] }

private lemma kunenGood_limit (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    {i : Language.set.ElementaryEmbedding (LClass a) (LClass a)} {κ : Ordinal.{u}}
    (hωκ : Ordinal.omega0 < κ)
    (hcard : ∀ δ : Ordinal.{u}, (embOrd i δ).card ≤ (δ.card + 1) ^ κ.card)
    {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) (ho1 : o < Ordinal.omega 1)
    (X : ∀ β < o, ZFClass.{u})
    (hX : ∀ β (hβ : β < o), KunenGood haL haV i κ (X β hβ)) :
    KunenGood haL haV i κ
      {z : ZFSet.{u} | z ∈ LClass a ∧ ∀ b : o.ToType,
        z ∈ X (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2} := by
  let Y : ZFClass.{u} :=
    {z : ZFSet.{u} | z ∈ LClass a ∧ ∀ b : o.ToType,
      z ∈ X (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2}
  have hτ_reg : (Order.succ κ.card).IsRegular :=
    Cardinal.isRegular_succ (Ordinal.aleph0_le_card.mpr hωκ.le)
  have hτ0 : (ℵ₀ : Cardinal.{u}) < Order.succ κ.card :=
    (Ordinal.aleph0_le_card.mpr hωκ.le).trans_lt (Order.lt_succ κ.card)
  have ho_ne : Nonempty o.ToType := Ordinal.nonempty_toType_iff.mpr ho.pos.ne'
  have ho_card : #o.ToType ≤ (ℵ₀ : Cardinal.{u}) := by
    rw [Cardinal.mk_toType]
    have h1 : o.card < Cardinal.aleph 1 := by
      rwa [← Cardinal.lt_ord, Cardinal.ord_aleph]
    rw [aleph_one_eq] at h1
    exact Order.lt_succ_iff.mp h1
  have helem : IsElemSubmodel Y (LClass a) :=
    isElemSubmodel_iInter_relConstructible haL
      (fun b : o.ToType ↦ X (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2)
      (fun b ↦ (hX _ _).elem) (fun b ↦ (hX _ _).mem_a)
  have haY : a ∈ Y := ⟨haL, fun b ↦ (hX _ _).mem_a⟩
  have hclub_mem : ∀ ν : Cardinal.{u}, GoodCard i κ ν →
      ∃ C : Set Ordinal.{u}, IsOrdClub ν.ord C ∧
        ∀ γ ∈ C, γ.cof = Order.succ κ.card → γ.toZFSet ∈ Y := by
    intro ν hν
    have hν0 : (ℵ₀ : Cardinal.{u}) < ν := hτ0.trans hν.2.1
    choose Cs hCs hfix using fun b : o.ToType ↦
      (hX (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2).club_fix ν hν
    refine ⟨⋂ b : o.ToType, Cs b,
      @isOrdClub_iInter ν hν.1 hν0 o.ToType ho_ne (ho_card.trans_lt hν0) Cs hCs,
      fun γ hγ hcof ↦ ⟨toZFSet_mem_relConstructibleClass _ γ, fun b ↦ ?_⟩⟩
    have hfixb := hfix b γ (Set.mem_iInter.mp hγ b) hcof
    have hmem_ran : γ.toZFSet ∈ embRange (invCollapseEmb haL haV
        (hX _ _).elem (hX _ _).mem_a (hX _ _).unb) :=
      ⟨⟨γ.toZFSet, toZFSet_mem_relConstructibleClass _ γ⟩,
        (toZFSet_embOrd _ γ).symm.trans (congrArg Ordinal.toZFSet hfixb)⟩
    rwa [embRange_invCollapseEmb] at hmem_ran
  have hunb : ∀ θ : Ordinal.{u}, ∃ β ≥ θ, β.toZFSet ∈ Y := by
    intro θ
    obtain ⟨ν, hν, hθν⟩ := exists_goodCard_gt hωκ hcard θ.card
    obtain ⟨C, hC, hCY⟩ := hclub_mem ν hν
    obtain ⟨γ, hγC, hθγ, hcof⟩ :=
      exists_cof_eq_of_isOrdClub hν.1 hτ_reg hν.2.1 hC (Cardinal.lt_ord.mpr hθν)
    exact ⟨γ, hθγ, hCY γ hγC hcof⟩
  let πY := invCollapseEmb haL haV helem haY hunb
  have hlt_good : ∀ ν : Cardinal.{u}, GoodCard i κ ν → ∀ δ < ν.ord, embOrd πY δ < ν.ord := by
    intro ν hν δ hδ
    have hlimν : Order.IsSuccLimit ν.ord := Cardinal.isSuccLimit_ord hν.1.aleph0_le
    by_contra hnot
    have hge : ν.ord ≤ embOrd πY δ := not_lt.mp hnot
    obtain ⟨C, hC, hCY⟩ := hclub_mem ν hν
    let g : δ.ToType → Ordinal.{u} := fun x ↦
      if embOrd πY (Ordinal.ToType.toOrd x).1 < ν.ord then
        embOrd πY (Ordinal.ToType.toOrd x).1 else 0
    have hglt : ∀ x : δ.ToType, g x < ν.ord := fun x ↦ by
      dsimp only [g]; split_ifs with h <;> [exact h; exact hlimν.pos]
    let bnd : Ordinal.{u} := ⨆ x : δ.ToType, g x
    have hbnd_lt : bnd < ν.ord := by
      refine Ordinal.iSup_lt_of_lt_cof ?_ hglt
      rw [hν.1.cof_ord, Cardinal.mk_toType]
      exact Cardinal.lt_ord.mp hδ
    obtain ⟨γ, hγC, hγge, hγcof⟩ :=
      exists_cof_eq_of_isOrdClub hν.1 hτ_reg hν.2.1 hC (hlimν.succ_lt hbnd_lt)
    have hγran : γ.toZFSet ∈ embRange πY := by
      rw [embRange_invCollapseEmb]; exact hCY γ hγC hγcof
    obtain ⟨ζ, hζ⟩ := exists_embOrd_eq_of_mem_embRange πY hγran
    have hζlt : ζ < δ := by
      by_contra hζge
      have hle := (strictMono_embOrd πY).monotone (not_lt.mp hζge)
      rw [hζ] at hle
      exact not_lt_of_ge (hge.trans hle) (hC.lt_of_mem hγC)
    let x : δ.ToType := Ordinal.ToType.mk ⟨ζ, hζlt⟩
    have hgx : g x = γ := by
      dsimp only [g, x]
      simp only [OrderIso.symm_apply_apply, hζ, hC.lt_of_mem hγC, ↓reduceIte]
    have hγle : γ ≤ bnd :=
      hgx ▸ le_ciSup (Ordinal.bddAbove_iff_small.mpr (small_range g)) x
    exact not_lt_of_ge (hγge.trans hγle) (lt_add_one bnd)
  have hfix_good : ∀ ν : Cardinal.{u}, GoodCard i κ ν → embOrd πY ν.ord = ν.ord := by
    intro ν hν
    refine le_antisymm ?_ (le_embOrd πY ν.ord)
    have hmemY : ν.ord.toZFSet ∈ Y := by
      refine ⟨toZFSet_mem_relConstructibleClass _ ν.ord, fun b ↦ ?_⟩
      have hfixb := (hX (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2).fix_good ν hν
      have hmem_ran : ν.ord.toZFSet ∈ embRange (invCollapseEmb haL haV
          (hX _ _).elem (hX _ _).mem_a (hX _ _).unb) :=
        ⟨⟨ν.ord.toZFSet, toZFSet_mem_relConstructibleClass _ ν.ord⟩,
          (toZFSet_embOrd _ ν.ord).symm.trans (congrArg Ordinal.toZFSet hfixb)⟩
      rwa [embRange_invCollapseEmb] at hmem_ran
    have hmem_ran : ν.ord.toZFSet ∈ embRange πY := by
      rw [embRange_invCollapseEmb]; exact hmemY
    obtain ⟨ζ, hζ⟩ := exists_embOrd_eq_of_mem_embRange πY hmem_ran
    have hle : ν.ord ≤ ζ := by
      by_contra hlt
      have h1 := hlt_good ν hν ζ (not_le.mp hlt)
      rw [hζ] at h1
      exact lt_irrefl _ h1
    exact ((strictMono_embOrd πY).monotone hle).trans_eq hζ
  have hclub_fix : ∀ ν : Cardinal.{u}, GoodCard i κ ν →
      ∃ C : Set Ordinal.{u}, IsOrdClub ν.ord C ∧
        ∀ γ ∈ C, γ.cof = Order.succ κ.card → embOrd πY γ = γ := by
    intro ν hν
    have hν0 : (ℵ₀ : Cardinal.{u}) < ν := hτ0.trans hν.2.1
    obtain ⟨C, hC, hCY⟩ := hclub_mem ν hν
    let D := {γ : Ordinal.{u} | γ < ν.ord ∧ ∀ δ < γ, embOrd πY δ < γ}
    have hD : IsOrdClub ν.ord D := isOrdClub_closurePoints hν.1 hν0 (hlt_good ν hν)
    refine ⟨C ∩ D, isOrdClub_inter hν.1 hν0 hC hD, fun γ ⟨hγC, hγD⟩ hcof ↦ ?_⟩
    refine le_antisymm ?_ (le_embOrd πY γ)
    have hmem_ran : γ.toZFSet ∈ embRange πY := by
      rw [embRange_invCollapseEmb]; exact hCY γ hγC hcof
    obtain ⟨ζ, hζ⟩ := exists_embOrd_eq_of_mem_embRange πY hmem_ran
    have hle : γ ≤ ζ := by
      by_contra hlt
      have h1 := hγD.2 ζ (not_le.mp hlt)
      rw [hζ] at h1
      exact lt_irrefl _ h1
    exact ((strictMono_embOrd πY).monotone hle).trans_eq hζ
  exact
    { elem := helem
      mem_a := haY
      unb := hunb
      lt_good := hlt_good
      fix_good := hfix_good
      club_fix := hclub_fix }

/-- Single successor step of the Kunen decreasing chain. -/
noncomputable def kunenStep (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (i : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (κ : Ordinal.{u}) (X : ZFClass.{u}) : ZFClass.{u} := by
  classical
  exact if h : KunenGood haL haV i κ X then
    embRange ((invCollapseEmb haL haV h.elem h.mem_a h.unb).comp i)
  else LClass a

private lemma kunenStep_of_good {haL : a ∈ LClass a}
    {haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u})}
    {i : Language.set.ElementaryEmbedding (LClass a) (LClass a)}
    {κ : Ordinal.{u}} {X : ZFClass.{u}} (h : KunenGood haL haV i κ X) :
    kunenStep haL haV i κ X =
      embRange ((invCollapseEmb haL haV h.elem h.mem_a h.unb).comp i) := by
  classical
  unfold kunenStep
  simp only [h, ↓reduceDIte]

/-- The Kunen decreasing chain of elementary submodels of `L[a]` indexed by `Ordinal.{u}`. -/
noncomputable def kunenClass (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (i : Language.set.ElementaryEmbedding (LClass a) (LClass a))
    (κ : Ordinal.{u}) (α : Ordinal.{u}) : ZFClass.{u} :=
  Ordinal.limitRecOn α
    (LClass a)
    (fun _ X ↦ kunenStep haL haV i κ X)
    (fun o _ ih ↦
      {z : ZFSet.{u} | z ∈ LClass a ∧ ∀ b : o.ToType,
        z ∈ ih (Ordinal.ToType.toOrd b).1 (Ordinal.ToType.toOrd b).2})

@[simp] lemma kunenClass_zero (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (i : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (κ : Ordinal.{u}) :
    kunenClass haL haV i κ 0 = LClass a :=
  Ordinal.limitRecOn_zero _ _ _

private lemma kunenClass_add_one (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (i : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (κ α : Ordinal.{u}) :
    kunenClass haL haV i κ (α + 1) =
      kunenStep haL haV i κ (kunenClass haL haV i κ α) :=
  Ordinal.limitRecOn_add_one α _ _ _

private lemma kunenClass_limit (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    (i : Language.set.ElementaryEmbedding (LClass a) (LClass a)) (κ : Ordinal.{u})
    {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    kunenClass haL haV i κ o =
      {z : ZFSet.{u} | z ∈ LClass a ∧ ∀ b : o.ToType,
        z ∈ kunenClass haL haV i κ (Ordinal.ToType.toOrd b).1} :=
  Ordinal.limitRecOn_limit o _ _ _ ho

private lemma kunenGood_kunenClass (haL : a ∈ LClass a)
    (haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}))
    {i : Language.set.ElementaryEmbedding (LClass a) (LClass a)} {κ : Ordinal.{u}}
    (hωκ : Ordinal.omega0 < κ)
    (hcard : ∀ δ : Ordinal.{u}, (embOrd i δ).card ≤ (δ.card + 1) ^ κ.card)
    (hfp : ∀ γ : Ordinal.{u}, κ.card < γ.cof → (∀ δ < γ, embOrd i δ < γ) → embOrd i γ = γ)
    (α : Ordinal.{u}) (hα : α < Ordinal.omega 1) :
    KunenGood haL haV i κ (kunenClass haL haV i κ α) := by
  induction α using Ordinal.limitRecOn with
  | zero => rw [kunenClass_zero]; exact kunenGood_LClass haL haV i κ
  | add_one α ih =>
    have hα' : α < Ordinal.omega 1 := (lt_add_one α).trans hα
    have hG := ih hα'
    rw [kunenClass_add_one, kunenStep_of_good hG]
    exact kunenGood_step haL haV hωκ hfp hG
  | limit o ho ih =>
    rw [kunenClass_limit haL haV i κ ho]
    exact kunenGood_limit haL haV hωκ hcard ho hα (fun β _ ↦ kunenClass haL haV i κ β)
      (fun β hβ ↦ ih β hβ (hβ.trans hα))

private lemma add_lt_omega_one {α β : Ordinal.{u}}
    (hα : α < Ordinal.omega 1) (hβ : β < Ordinal.omega 1) :
    α + β < Ordinal.omega 1 := by
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord, aleph_one_eq] at hα hβ ⊢
  rw [Ordinal.card_add]
  have h1 : α.card + β.card ≤ (ℵ₀ : Cardinal.{u}) + ℵ₀ :=
    add_le_add (Order.lt_succ_iff.mp hα) (Order.lt_succ_iff.mp hβ)
  rw [Cardinal.add_eq_self le_rfl] at h1
  exact Order.lt_succ_iff.mpr h1

end KunenChain

/-! ### Section 5: Uncountable Silver indiscernibles of $L[x]$ -/

section SilverIndiscernibles

/-- **Silver indiscernibles from $x^\#$**: from `HasRealSharp x`, there exist an ordinal `μ` and an
uncountable subset `H ⊆ μ.ToType` (`ℵ₀ < #H`) such that any two strictly increasing `n`-tuples
from `H` satisfy the exact same $\mathcal{L}_{\in}$-formulas in `L[x]` over arbitrary parameters
`ps` that are either subsets of $V_\omega$ or equal to `μ.toZFSet`. -/
theorem exists_sharp_indiscernibles (x : ℕ → ℕ) (hsharp : HasRealSharp.{u} x) :
    ∃ (μ : Ordinal.{u}) (H : Set μ.ToType),
      (ℵ₀ : Cardinal.{u}) < #H ∧
      ∀ {m n : ℕ} (ps : Fin m → relConstructibleReal.{u} x)
        (_hps : ∀ k, (ps k).1 ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) ∨
          (ps k).1 = μ.toZFSet)
        (φ : Language.set.BoundedFormula Empty (m + n))
        (α β : Fin n → μ.ToType),
        StrictMono α → StrictMono β → (∀ r, α r ∈ H) → (∀ r, β r ∈ H) →
        (φ.Realize Empty.elim
          (Fin.append ps (fun r ↦ ⟨(Ordinal.ToType.toOrd (α r)).1.toZFSet,
            toZFSet_mem_relConstructibleClass _ _⟩)) ↔
         φ.Realize Empty.elim
          (Fin.append ps (fun r ↦ ⟨(Ordinal.ToType.toOrd (β r)).1.toZFSet,
            toZFSet_mem_relConstructibleClass _ _⟩))) := by
  let a := baireRealToZFSet.{u} x
  have haL : a ∈ LClass a := baireRealToZFSet_mem_relConstructibleReal x
  have haV : a ⊆ vonNeumann (Ordinal.omega0 : Ordinal.{u}) := fun z hz ↦
    mem_vonNeumann.mpr ((rank_lt_of_mem hz).trans_eq (rank_baireRealToZFSet_eq_omega0 x))
  have hL := isInnerModel_relConstructibleClass (a : ZFClass.{u})
  obtain ⟨i, κ, hωκ, hi_fix, hi_crit, hcard, hfp⟩ := hasRealSharp_factorization x hsharp
  let X (α : Ordinal.{u}) : ZFClass.{u} := kunenClass haL haV i κ α
  have hG (α : Ordinal.{u}) (hα : α < Ordinal.omega 1) : KunenGood haL haV i κ (X α) :=
    kunenGood_kunenClass haL haV hωκ hcard hfp α hα
  let π (α : Ordinal.{u}) (hα : α < Ordinal.omega 1) :
      Language.set.ElementaryEmbedding (LClass a) (LClass a) :=
    invCollapseEmb haL haV (hG α hα).elem (hG α hα).mem_a (hG α hα).unb
  have hran_π (α : Ordinal.{u}) (hα : α < Ordinal.omega 1) : embRange (π α hα) = X α :=
    embRange_invCollapseEmb haL haV (hG α hα).elem (hG α hα).mem_a (hG α hα).unb
  have hπ0 : ∀ h0 : (0 : Ordinal.{u}) < Ordinal.omega 1,
      π 0 h0 = ElementaryEmbedding.refl Language.set (LClass a) := fun h0 ↦
    invCollapseEmb_unique haL haV (hG 0 h0).elem (hG 0 h0).mem_a (hG 0 h0).unb
      (by rw [embRange_refl]; exact (kunenClass_zero haL haV i κ).symm)
  have hπ_congr {α β : Ordinal.{u}} (h : α = β) (hα : α < Ordinal.omega 1)
      (hβ : β < Ordinal.omega 1) : π α hα = π β hβ := by
    subst h; rfl
  have hπsucc (α : Ordinal.{u}) (hα1 : α + 1 < Ordinal.omega 1) :
      π (α + 1) hα1 = (π α ((lt_add_one α).trans hα1)).comp i := by
    have hα : α < Ordinal.omega 1 := (lt_add_one α).trans hα1
    refine invCollapseEmb_unique haL haV (hG (α + 1) hα1).elem (hG (α + 1) hα1).mem_a
      (hG (α + 1) hα1).unb ?_
    change embRange ((π α hα).comp i) = kunenClass haL haV i κ (α + 1)
    rw [kunenClass_add_one, kunenStep_of_good (hG α hα)]
  have hπ1 : ∀ h1 : (1 : Ordinal.{u}) < Ordinal.omega 1, π 1 h1 = i := fun h1 ↦ by
    have h0 : (0 : Ordinal.{u}) < Ordinal.omega 1 := (zero_lt_one).trans h1
    have hEq := hπsucc 0 (by simpa using h1)
    have hπ1' : π 1 h1 = (π 0 h0).comp i :=
      (hπ_congr (zero_add (1 : Ordinal.{u})).symm h1 (by simpa using h1)).trans hEq
    rw [hπ1', hπ0 h0]
    exact ElementaryEmbedding.ext fun z ↦ rfl
  -- Antitonicity of `X` below `ω₁`
  have hanti : ∀ β < Ordinal.omega 1, ∀ α ≤ β, X β ⊆ X α := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero => intro _ α hα; rw [le_antisymm hα zero_le]
    | add_one β ih =>
      intro hβ1 α hα
      rcases eq_or_lt_of_le hα with rfl | hlt
      · exact Set.Subset.rfl
      · have hαle : α ≤ β := Order.lt_succ_iff.mp hlt
        have hβ : β < Ordinal.omega 1 := (lt_add_one β).trans hβ1
        have hsub1 : X (β + 1) ⊆ X β := by
          change kunenClass haL haV i κ (β + 1) ⊆ X β
          rw [kunenClass_add_one, kunenStep_of_good (hG β hβ)]
          rintro y ⟨z, rfl⟩
          exact (hran_π β hβ).le ⟨i z, rfl⟩
        exact hsub1.trans (ih hβ α hαle)
    | limit o ho ih =>
      intro ho1 α hα
      rcases eq_or_lt_of_le hα with rfl | hlt
      · exact Set.Subset.rfl
      · intro z hz
        change z ∈ kunenClass haL haV i κ o at hz
        rw [kunenClass_limit haL haV i κ ho] at hz
        have h1 := hz.2 (Ordinal.ToType.mk ⟨α, hlt⟩)
        simpa using h1
  -- Semigroup law: `π (α + β) = (π α).comp (π β)` for all `α, β < ω₁`
  have hsemi : ∀ α (hα : α < Ordinal.omega 1) (β : Ordinal.{u}) (hβ : β < Ordinal.omega 1),
      π (α + β) (add_lt_omega_one hα hβ) = (π α hα).comp (π β hβ) := by
    intro α hα β
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro h0
      have hEq : π (α + 0) (add_lt_omega_one hα h0) = π α hα :=
        hπ_congr (add_zero α) (add_lt_omega_one hα h0) hα
      rw [hEq, hπ0 h0]
      exact ElementaryEmbedding.ext fun z ↦ rfl
    | add_one β ih =>
      intro hβ1
      have hβ : β < Ordinal.omega 1 := (lt_add_one β).trans hβ1
      have h2 : α + (β + 1) = (α + β) + 1 := (add_assoc α β 1).symm
      have hleft : π (α + (β + 1)) (add_lt_omega_one hα hβ1) =
          (π (α + β) (add_lt_omega_one hα hβ)).comp i := by
        have hstep := hπsucc (α + β) (h2 ▸ add_lt_omega_one hα hβ1)
        exact (hπ_congr h2 (add_lt_omega_one hα hβ1) (h2 ▸ add_lt_omega_one hα hβ1)).trans hstep
      have hright : π (β + 1) hβ1 = (π β hβ).comp i := hπsucc β hβ1
      rw [hleft, ih hβ, hright]
      exact ElementaryEmbedding.ext fun z ↦ rfl
    | limit o ho ih =>
      intro ho1
      have hlim_add : Order.IsSuccLimit (α + o) := Ordinal.isSuccLimit_add α ho
      have hran_eq : embRange ((π α hα).comp (π o ho1)) = X (α + o) := by
        change embRange ((π α hα).comp (π o ho1)) = kunenClass haL haV i κ (α + o)
        rw [kunenClass_limit haL haV i κ hlim_add]
        ext z
        constructor
        · rintro ⟨v, rfl⟩
          refine ⟨((π α hα) ((π o ho1) v)).2, fun b ↦ ?_⟩
          let δ := (Ordinal.ToType.toOrd b).1
          have hδ : δ < α + o := (Ordinal.ToType.toOrd b).2
          rcases lt_or_ge δ α with hδα | hαδ
          · exact hanti α hα δ hδα.le (hran_π α hα ▸ ⟨(π o ho1) v, rfl⟩)
          · let γ := δ - α
            have hαγ : α + γ = δ := Ordinal.add_sub_cancel_of_le hαδ
            have hγo : γ < o := by
              rw [← add_lt_add_iff_left α, hαγ]; exact hδ
            have hγ1 : γ < Ordinal.omega 1 := hγo.trans ho1
            have hvγ : ((π o ho1) v).1 ∈ X γ :=
              hanti o ho1 γ hγo.le (hran_π o ho1 ▸ ⟨v, rfl⟩)
            rw [← hran_π γ hγ1] at hvγ
            obtain ⟨u, hu⟩ := hvγ
            have huEq : (π γ hγ1) u = (π o ho1) v := Subtype.ext hu
            have hmem : ((π α hα) ((π γ hγ1) u)).1 ∈ X (α + γ) := by
              rw [← hran_π (α + γ) (add_lt_omega_one hα hγ1), ih γ hγo hγ1]
              exact ⟨u, rfl⟩
            rwa [huEq, hαγ] at hmem
        · rintro ⟨_, hball⟩
          have hαlt : α < α + o := lt_add_of_pos_right α ho.pos
          have hzα : z ∈ X α := by
            simpa using hball (Ordinal.ToType.mk ⟨α, hαlt⟩)
          rw [← hran_π α hα] at hzα
          obtain ⟨w, hw⟩ := hzα
          have hw_o : w.1 ∈ X o := by
            change w.1 ∈ kunenClass haL haV i κ o
            rw [kunenClass_limit haL haV i κ ho]
            refine ⟨w.2, fun b ↦ ?_⟩
            let γ := (Ordinal.ToType.toOrd b).1
            have hγo : γ < o := (Ordinal.ToType.toOrd b).2
            have hγ1 : γ < Ordinal.omega 1 := hγo.trans ho1
            have hαγ_lt : α + γ < α + o := (add_lt_add_iff_left α).mpr hγo
            have hz_αγ : z ∈ X (α + γ) := by
              simpa using hball (Ordinal.ToType.mk ⟨α + γ, hαγ_lt⟩)
            rw [← hran_π (α + γ) (add_lt_omega_one hα hγ1), ih γ hγo hγ1] at hz_αγ
            obtain ⟨u, hu⟩ := hz_αγ
            have hwu : (π γ hγ1) u = w := (π α hα).injective (Subtype.ext (hu.trans hw.symm))
            change w.1 ∈ X γ
            rw [← hran_π γ hγ1]
            exact ⟨u, congrArg Subtype.val hwu⟩
          rw [← hran_π o ho1] at hw_o
          obtain ⟨v, hv⟩ := hw_o
          have hvEq : (π o ho1) v = w := Subtype.ext hv
          exact ⟨v, by change ((π α hα) ((π o ho1) v)).1 = z; rw [hvEq, hw]⟩
      exact invCollapseEmb_unique haL haV
        (hG (α + o) (add_lt_omega_one hα ho1)).elem
        (hG (α + o) (add_lt_omega_one hα ho1)).mem_a
        (hG (α + o) (add_lt_omega_one hα ho1)).unb hran_eq
  -- Pointwise fixation below `κ` for every `π α`
  have hπ_fix_lt : ∀ α (hα : α < Ordinal.omega 1), ∀ ξ < κ, embOrd (π α hα) ξ = ξ := by
    intro α
    induction α using Ordinal.limitRecOn with
    | zero => intro h0 ξ _; rw [hπ0 h0, embOrd_refl]
    | add_one α ih =>
      intro hα1 ξ hξ
      have hα : α < Ordinal.omega 1 := (lt_add_one α).trans hα1
      rw [hπsucc α hα1, embOrd_comp, hi_fix ξ hξ, ih hα ξ hξ]
    | limit o ho ih =>
      intro ho1 ξ hξ
      have hsub_ξ : ∀ η ≤ ξ, η.toZFSet ∈ X o := by
        intro η hη
        change η.toZFSet ∈ kunenClass haL haV i κ o
        rw [kunenClass_limit haL haV i κ ho]
        refine ⟨hL.toZFSet_mem η, fun b ↦ ?_⟩
        let β := (Ordinal.ToType.toOrd b).1
        have hβ : β < o := (Ordinal.ToType.toOrd b).2
        have hβ1 : β < Ordinal.omega 1 := hβ.trans ho1
        have hmem_ran : η.toZFSet ∈ embRange (π β hβ1) :=
          ⟨⟨η.toZFSet, hL.toZFSet_mem η⟩,
            (toZFSet_embOrd (π β hβ1) η).symm.trans
              (congrArg Ordinal.toZFSet (ih β hβ hβ1 η (hη.trans_lt hξ)))⟩
        rwa [hran_π β hβ1] at hmem_ran
      have hcoll : ∀ η : Ordinal.{u}, ∀ hη : η ≤ ξ,
          @mostowskiCollapse.{u} (X o) (Subrel (· ∈ ·) (· ∈ X o))
            (wellFounded_subrel_elem (X o)) (small_predecessors_subrel_elem (X o))
            ⟨η.toZFSet, hsub_ξ η hη⟩ = η.toZFSet := by
        intro η
        refine Ordinal.lt_wf.induction
          (motive := fun η ↦ ∀ hη : η ≤ ξ,
            @mostowskiCollapse.{u} (X o) (Subrel (· ∈ ·) (· ∈ X o))
              (wellFounded_subrel_elem (X o)) (small_predecessors_subrel_elem (X o))
              ⟨η.toZFSet, hsub_ξ η hη⟩ = η.toZFSet)
          η fun η ihη hηξ ↦ ?_
        ext z
        rw [@mem_mostowskiCollapse_iff.{u} (X o) (Subrel (· ∈ ·) (· ∈ X o))
          (wellFounded_subrel_elem (X o)) (small_predecessors_subrel_elem (X o))]
        constructor
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨ζ, hζη, hyEq⟩ := Ordinal.mem_toZFSet_iff.mp hy
          have hsub : y = ⟨ζ.toZFSet, hsub_ξ ζ (hζη.le.trans hηξ)⟩ := Subtype.ext hyEq.symm
          rw [hsub, ihη ζ hζη (hζη.le.trans hηξ)]
          exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hζη
        · intro hz
          obtain ⟨ζ, hζη, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
          exact ⟨⟨ζ.toZFSet, hsub_ξ ζ (hζη.le.trans hηξ)⟩,
            Ordinal.toZFSet_mem_toZFSet_iff.mpr hζη, ihη ζ hζη (hζη.le.trans hηξ)⟩
      apply Ordinal.toZFSet_injective
      rw [toZFSet_embOrd]
      let r := Subrel (· ∈ · : ZFSet.{u} → ZFSet.{u} → Prop) (· ∈ X o)
      let hwf := wellFounded_subrel_elem (X o)
      let hsm := small_predecessors_subrel_elem (X o)
      let hext := isExtensional_subrel_of_isElemSubmodel hL.isTransitiveClass (hG o ho1).elem
      let hImg := @mostowskiImage_eq_relConstructibleClass a haL haV (X o)
        (hG o ho1).elem (hG o ho1).mem_a (hG o ho1).unb hwf hsm
      change ((@mostowskiRelIso.{u} (X o) r hwf hsm hext).symm
        ⟨ξ.toZFSet, hImg.symm ▸ hL.toZFSet_mem ξ⟩).1 = ξ.toZFSet
      have hsymm : (@mostowskiRelIso.{u} (X o) r hwf hsm hext).symm
          ⟨ξ.toZFSet, hImg.symm ▸ hL.toZFSet_mem ξ⟩ = ⟨ξ.toZFSet, hsub_ξ ξ le_rfl⟩ := by
        apply (@mostowskiRelIso.{u} (X o) r hwf hsm hext).injective
        apply Subtype.ext
        simp only [RelIso.apply_symm_apply, mostowskiRelIso_apply]
        exact (hcoll ξ le_rfl).symm
      rw [hsymm]
  -- Pick a GoodCard `ν > κ.card` and set `μ := ν.ord`.
  obtain ⟨ν, hν, hκν⟩ := exists_goodCard_gt hωκ hcard κ.card
  let μ : Ordinal.{u} := ν.ord
  have hκμ : κ < μ := Cardinal.lt_ord.mpr hκν
  let κSeq (α : Ordinal.{u}) : Ordinal.{u} :=
    if hα : α < Ordinal.omega 1 then embOrd (π α hα) κ else 0
  have hκSeq_eq (α : Ordinal.{u}) (hα : α < Ordinal.omega 1) : κSeq α = embOrd (π α hα) κ := by
    simp only [κSeq, hα, ↓reduceDIte]
  have hκSeq_lt (α : Ordinal.{u}) (hα : α < Ordinal.omega 1) : κSeq α < μ := by
    rw [hκSeq_eq α hα]
    exact (hG α hα).lt_good ν hν κ hκμ
  have hκSeq_mono : ∀ {α β : Ordinal.{u}}, α < β → β < Ordinal.omega 1 → κSeq α < κSeq β := by
    intro α β hαβ hβ
    have hα : α < Ordinal.omega 1 := hαβ.trans hβ
    let γ := β - α
    have hαγ : α + γ = β := Ordinal.add_sub_cancel_of_le hαβ.le
    have hγpos : 0 < γ := by
      by_contra h0
      rw [le_antisymm (not_lt.mp h0) zero_le, add_zero] at hαγ
      exact hαβ.ne hαγ
    have hγ1 : γ < Ordinal.omega 1 :=
      (le_add_left_ord α γ).trans_lt (hαγ.symm ▸ hβ)
    have h1le : (1 : Ordinal.{u}) ≤ γ := one_le_of_pos hγpos
    let δ := γ - 1
    have h1δ : 1 + δ = γ := Ordinal.add_sub_cancel_of_le h1le
    have h1ω : (1 : Ordinal.{u}) < Ordinal.omega 1 := h1le.trans_lt hγ1
    have hδω : δ < Ordinal.omega 1 := (le_add_left_ord 1 δ).trans_lt (h1δ.symm ▸ hγ1)
    have hκ_lt_γ : κ < embOrd (π γ hγ1) κ := by
      have hs : π γ hγ1 = (π 1 h1ω).comp (π δ hδω) :=
        (hπ_congr h1δ.symm hγ1 (add_lt_omega_one h1ω hδω)).trans (hsemi 1 h1ω δ hδω)
      rw [hs, embOrd_comp, hπ1 h1ω]
      exact hi_crit.trans_le ((strictMono_embOrd i).monotone (le_embOrd (π δ hδω) κ))
    rw [hκSeq_eq α hα, hκSeq_eq β hβ]
    have hs : π β hβ = (π α hα).comp (π γ hγ1) :=
      (hπ_congr hαγ.symm hβ (add_lt_omega_one hα hγ1)).trans (hsemi α hα γ hγ1)
    rw [hs, embOrd_comp]
    exact strictMono_embOrd (π α hα) hκ_lt_γ
  -- Build `H : Set μ.ToType` as the range of `κSeq` on `(Ordinal.omega 1).ToType`.
  let embH : (Ordinal.omega 1).ToType → μ.ToType := fun z ↦
    Ordinal.ToType.mk ⟨κSeq (Ordinal.ToType.toOrd z).1, hκSeq_lt _ (Ordinal.ToType.toOrd z).2⟩
  have hembH_mono : StrictMono embH := fun z1 z2 hz ↦ by
    dsimp only [embH]
    rw [OrderIso.lt_iff_lt]
    exact hκSeq_mono (Ordinal.ToType.mk.symm.strictMono hz) (Ordinal.ToType.toOrd z2).2
  let H : Set μ.ToType := Set.range embH
  have hH_card : (ℵ₀ : Cardinal.{u}) < #H := by
    rw [Cardinal.mk_range_eq embH hembH_mono.injective, Cardinal.mk_toType,
      ← Cardinal.ord_aleph, Cardinal.card_ord, aleph_one_eq]
    exact Order.lt_succ ℵ₀
  -- Helper: natural numbers are `< ω₁`.
  have hnat_lt_ω1 (k : ℕ) : (k : Ordinal.{u}) < Ordinal.omega 1 := by
    have h1 : (k : Ordinal.{u}) < Ordinal.omega0 := Ordinal.lt_omega0.mpr ⟨k, rfl⟩
    exact h1.trans (by
      rw [← Ordinal.omega_zero]
      exact Ordinal.omega.strictMono zero_lt_one)
  -- Core indiscernibility induction on `n : ℕ`
  have hind : ∀ (n : ℕ) {m : ℕ} (ps : Fin m → LClass a)
      (_hps : ∀ k, ∀ o (ho : o < Ordinal.omega 1), π o ho (ps k) = ps k)
      (φ : Language.set.BoundedFormula Empty (m + n))
      (α : Fin n → Ordinal.{u}) (_hαm : StrictMono α) (_hα1 : ∀ r, α r < Ordinal.omega 1),
      φ.Realize Empty.elim
        (Fin.append ps (fun r ↦ ⟨(κSeq (α r)).toZFSet, hL.toZFSet_mem _⟩)) ↔
      φ.Realize Empty.elim
        (Fin.append ps (fun r ↦ ⟨(κSeq (r.1 : Ordinal.{u})).toZFSet, hL.toZFSet_mem _⟩)) := by
    intro n
    induction n with
    | zero =>
      intro m ps _ φ α _ _
      refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
      funext k
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ b.elim0) k
      rw [Fin.append_left, Fin.append_left]
    | succ n ih =>
      intro m ps hps φ α hαm hα1
      let α0 : Ordinal.{u} := α 0
      have hα0 : α0 < Ordinal.omega 1 := hα1 0
      let β : Fin n → Ordinal.{u} := fun j ↦ α j.succ - α0
      have hαβ (j : Fin n) : α0 + β j = α j.succ :=
        Ordinal.add_sub_cancel_of_le (hαm (Fin.succ_pos j)).le
      have hβpos (j : Fin n) : 0 < β j := by
        by_contra h0
        have hEq := hαβ j
        rw [le_antisymm (not_lt.mp h0) zero_le, add_zero] at hEq
        exact (hαm (Fin.succ_pos j)).ne hEq
      have hβ1 (j : Fin n) : β j < Ordinal.omega 1 :=
        (le_add_left_ord α0 (β j)).trans_lt (hαβ j ▸ hα1 j.succ)
      let γ : Fin n → Ordinal.{u} := fun j ↦ β j - 1
      have h1γ (j : Fin n) : 1 + γ j = β j :=
        Ordinal.add_sub_cancel_of_le (one_le_of_pos (hβpos j))
      have hγ1 (j : Fin n) : γ j < Ordinal.omega 1 :=
        (le_add_left_ord 1 (γ j)).trans_lt (h1γ j ▸ hβ1 j)
      have hγm : StrictMono γ := fun j1 j2 hj ↦ by
        rw [← add_lt_add_iff_left (1 : Ordinal.{u}), h1γ, h1γ,
          ← add_lt_add_iff_left α0, hαβ, hαβ]
        exact hαm (Fin.succ_lt_succ_iff.mpr hj)
      have h0ω : (0 : Ordinal.{u}) < Ordinal.omega 1 := by simpa using hnat_lt_ω1 0
      have h1ω : (1 : Ordinal.{u}) < Ordinal.omega 1 := by simpa using hnat_lt_ω1 1
      have hκ0 : κSeq 0 = κ := by rw [hκSeq_eq 0 h0ω, hπ0 h0ω, embOrd_refl]
      have hπ_κSeq (o : Ordinal.{u}) (ho : o < Ordinal.omega 1)
          (δ : Ordinal.{u}) (hδ : δ < Ordinal.omega 1) :
          π o ho ⟨(κSeq δ).toZFSet, hL.toZFSet_mem _⟩ =
            ⟨(κSeq (o + δ)).toZFSet, hL.toZFSet_mem _⟩ := by
        apply Subtype.ext
        rw [hκSeq_eq δ hδ, hκSeq_eq (o + δ) (add_lt_omega_one ho hδ),
          ← toZFSet_embOrd (π o ho), hsemi o ho δ hδ, embOrd_comp]
      -- Step A: shift by `π α0`
      have hstepA :
          φ.Realize Empty.elim
            (Fin.append ps (fun r ↦ ⟨(κSeq (α r)).toZFSet, hL.toZFSet_mem _⟩)) ↔
          φ.Realize Empty.elim
            (Fin.append ps
              (Fin.cons ⟨κ.toZFSet, hL.toZFSet_mem κ⟩
                (fun j ↦ ⟨(κSeq (β j)).toZFSet, hL.toZFSet_mem _⟩))) := by
        have hmap := (π α0 hα0).map_boundedFormula φ Empty.elim
          (Fin.append ps (Fin.cons ⟨κ.toZFSet, hL.toZFSet_mem κ⟩
            (fun j ↦ ⟨(κSeq (β j)).toZFSet, hL.toZFSet_mem _⟩)))
        have hc0 : π α0 hα0 ∘ Empty.elim = Empty.elim := funext fun z ↦ z.elim
        have hc1 : π α0 hα0 ∘
            Fin.append ps (Fin.cons ⟨κ.toZFSet, hL.toZFSet_mem κ⟩
              (fun j ↦ ⟨(κSeq (β j)).toZFSet, hL.toZFSet_mem _⟩)) =
            Fin.append ps (fun r ↦ ⟨(κSeq (α r)).toZFSet, hL.toZFSet_mem _⟩) := by
          funext k
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
          · simp [Fin.append_left, hps a α0 hα0]
          · refine Fin.cases ?_ (fun j ↦ ?_) b
            · simp only [Function.comp_apply, Fin.append_right, Fin.cons_zero]
              apply Subtype.ext
              rw [← toZFSet_embOrd (π α0 hα0) κ, hκSeq_eq α0 hα0]
            · simp only [Function.comp_apply, Fin.append_right, Fin.cons_succ]
              rw [hπ_κSeq α0 hα0 (β j) (hβ1 j), hαβ j]
        rw [hc0, hc1] at hmap
        exact hmap
      -- Step B: form `S₁, S₂ ∈ L[a]` as subsets of `κ.toZFSet` and prove `S₁ = S₂` by IH.
      -- Reindex `φ` to `φ_split` placing the split variable `z ∈ κ` at index `m`.
      let σ_split : Fin (m + (n + 1)) → Fin ((m + 1) + n) :=
        Fin.addCases (fun a ↦ Fin.castAdd n a.castSucc)
          (Fin.cases (Fin.castAdd n (Fin.last m)) (fun j ↦ Fin.natAdd (m + 1) j))
      let φ_split : Language.set.BoundedFormula Empty ((m + 1) + n) :=
        reindexBF σ_split Empty.elim φ
      have hφ_split (z : LClass a) (ws : Fin n → LClass a) :
          φ_split.Realize Empty.elim (Fin.append (Fin.snoc ps z) ws) ↔
            φ.Realize Empty.elim (Fin.append ps (Fin.cons z ws)) := by
        rw [realize_reindexBF]
        have hc0 : (Empty.elim ∘ Empty.elim : Empty → LClass a) = Empty.elim :=
          funext fun u ↦ u.elim
        have hc : Fin.append (Fin.snoc ps z) ws ∘ σ_split = Fin.append ps (Fin.cons z ws) := by
          funext k
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
          · simp [σ_split, Fin.append_left, Fin.snoc_castSucc]
          · refine Fin.cases ?_ (fun j ↦ ?_) b
            · simp [σ_split, Fin.append_left, Fin.append_right]
            · simp [σ_split, Fin.append_right]
        rw [hc0, hc]
      -- Direct `BoundedFormula Empty (2 + m + n)` for Comprehension and `π 1`
      let σ_comp : Fin (m + (n + 1)) → Fin (2 + m + n + 1) :=
        Fin.addCases (fun a ↦ ⟨2 + a.1, by omega⟩)
          (Fin.cases (Fin.last (2 + m + n)) (fun j ↦ ⟨2 + m + j.1, by omega⟩))
      let φ_body : Language.set.BoundedFormula Empty (2 + m + n + 1) :=
        reindexBF σ_comp Empty.elim φ
      -- Vars of `compDefF`: `0 := κ, 1 := S, 2..2+m-1 := ps, 2+m..2+m+n-1 := ws`
      let compDefF : Language.set.BoundedFormula Empty (2 + m + n) :=
        bdAll (Term.var (Sum.inr ⟨0, by omega⟩))
          (((lastVar (2 + m + n)).bdMem (Term.var (Sum.inr ⟨1, by omega⟩))).iff φ_body)
      have hcompDef_real (K S : LClass a) (qs : Fin m → LClass a) (ws : Fin n → LClass a) :
          compDefF.Realize Empty.elim (Fin.append (Fin.append ![K, S] qs) ws) ↔
            ∀ z : LClass a, z.1 ∈ K.1 →
              (z.1 ∈ S.1 ↔ φ.Realize Empty.elim (Fin.append qs (Fin.cons z ws))) := by
        simp only [compDefF, realize_bdAll, realize_iff, Term.realize_bdMem,
          ZFClass.relMap_memSymb, realize_lastVar]
        have hK : (Fin.append (Fin.append ![K, S] qs) ws
            (⟨0, by omega⟩ : Fin (2 + m + n))).1 = K.1 := by
          have h0 : (⟨0, by omega⟩ : Fin (2 + m + n)) =
              Fin.castAdd n (Fin.castAdd m ⟨0, by omega⟩) := Fin.ext rfl
          rw [h0]; simp [Fin.append_left]
        refine forall_congr' fun z ↦ imp_congr (by
          simp only [Term.realize_var, Sum.elim_inr]
          change z.1 ∈ (Fin.append (Fin.append ![K, S] qs) ws ⟨0, by omega⟩).1 ↔ z.1 ∈ K.1
          rw [hK]) ?_
        have hS : (Fin.snoc (α := fun _ ↦ LClass a) (Fin.append (Fin.append ![K, S] qs) ws) z
            (⟨1, by omega⟩ : Fin (2 + m + n + 1))).1 = S.1 := by
          have h1 : (⟨1, by omega⟩ : Fin (2 + m + n + 1)) =
              (Fin.castAdd n (Fin.castAdd m ⟨1, by omega⟩)).castSucc := Fin.ext rfl
          rw [h1]; simp [Fin.snoc_castSucc, Fin.append_left]
        refine iff_congr (by
          simp only [Term.realize_var, Sum.elim_inr]
          change z.1 ∈ (Fin.snoc (α := fun _ ↦ LClass a) (Fin.append (Fin.append ![K, S] qs) ws) z
            ⟨1, by omega⟩).1 ↔ z.1 ∈ S.1
          rw [hS]) ?_
        rw [realize_reindexBF]
        have hc0 : (Empty.elim ∘ Empty.elim : Empty → LClass a) = Empty.elim :=
          funext fun u ↦ u.elim
        have hc : Fin.snoc (Fin.append (Fin.append ![K, S] qs) ws) z ∘ σ_comp =
            Fin.append qs (Fin.cons z ws) := by
          funext k
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
          · have h1 : (⟨2 + a.1, by omega⟩ : Fin (2 + m + n + 1)) =
                (Fin.castAdd n (Fin.natAdd 2 a)).castSucc := Fin.ext rfl
            simp only [Function.comp_apply, σ_comp, Fin.addCases_left, h1, Fin.snoc_castSucc,
              Fin.append_left, Fin.append_right]
          · refine Fin.cases ?_ (fun j ↦ ?_) b
            · simp [σ_comp, Fin.append_right]
            · have h1 : (⟨2 + m + j.1, by omega⟩ : Fin (2 + m + n + 1)) =
                  (Fin.natAdd (2 + m) j).castSucc := Fin.ext rfl
              simp only [Function.comp_apply, σ_comp, Fin.addCases_right, Fin.cases_succ, h1,
                Fin.snoc_castSucc, Fin.append_right, Fin.cons_succ]
        rw [hc0, hc]
      -- Build `S₁, S₂ ∈ L[a]` via Comprehension
      let ws₁ : Fin n → LClass a := fun j ↦ ⟨(κSeq (γ j)).toZFSet, hL.toZFSet_mem _⟩
      let ws₂ : Fin n → LClass a := fun j ↦ ⟨(κSeq (j.1 : Ordinal.{u})).toZFSet, hL.toZFSet_mem _⟩
      let mkSep (ws : Fin n → LClass a) :
          {S : LClass a // S.1 ⊆ κ.toZFSet ∧ ∀ z : LClass a, z.1 ∈ κ.toZFSet →
            (z.1 ∈ S.1 ↔ φ.Realize Empty.elim (Fin.append ps (Fin.cons z ws)))} :=
        let g_sub : Fin (m + (n + 1)) → LClass a ⊕ Fin 1 :=
          Fin.addCases (fun a ↦ Sum.inl (ps a))
            (Fin.cases (Sum.inr 0) (fun j ↦ Sum.inl (ws j)))
        let ψ_param : Language.set.BoundedFormula (LClass a) 1 := substBoundBF g_sub φ
        let S := κ.toZFSet.sep (fun z ↦ ∃ hz : z ∈ LClass a, ψ_param.Realize id ![⟨z, hz⟩])
        have hSL : S ∈ LClass a :=
          hL.satisfiesComprehension.sep_boundedFormula_mem (hL.toZFSet_mem κ) ψ_param
        ⟨⟨S, hSL⟩, fun u hu ↦ (mem_sep.mp (show u ∈ S from hu)).1, fun z hz ↦ by
          simp only [S, mem_sep, hz, true_and]
          have hreal := realize_substBoundBF g_sub φ id ![z]
          have h2 : (fun u ↦ Sum.elim id ![z] (g_sub u)) = Fin.append ps (Fin.cons z ws) := by
            funext k
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
            · simp [g_sub, Fin.append_left]
            · refine Fin.cases ?_ (fun j ↦ ?_) b <;> simp [g_sub, Fin.append_right]
          rw [h2] at hreal
          exact ⟨fun ⟨_, hψ⟩ ↦ hreal.mp hψ, fun hφ ↦ ⟨z.2, hreal.mpr hφ⟩⟩⟩
      let S₁ := (mkSep ws₁).1
      let S₂ := (mkSep ws₂).1
      have hsub1 : S₁.1 ⊆ κ.toZFSet := (mkSep ws₁).2.1
      have hsub2 : S₂.1 ⊆ κ.toZFSet := (mkSep ws₂).2.1
      have hS₁ : ∀ z : LClass a, z.1 ∈ κ.toZFSet →
          (z.1 ∈ S₁.1 ↔ φ.Realize Empty.elim (Fin.append ps (Fin.cons z ws₁))) := (mkSep ws₁).2.2
      have hS₂ : ∀ z : LClass a, z.1 ∈ κ.toZFSet →
          (z.1 ∈ S₂.1 ↔ φ.Realize Empty.elim (Fin.append ps (Fin.cons z ws₂))) := (mkSep ws₂).2.2
      have hS_eq : S₁ = S₂ := by
        apply Subtype.ext; ext z
        by_cases hz : z ∈ κ.toZFSet
        · have hzL : z ∈ LClass a := hL.isTransitiveClass.mem_of_mem (hL.toZFSet_mem κ) hz
          let zL : LClass a := ⟨z, hzL⟩
          obtain ⟨ξ, hξκ, hzEq⟩ := Ordinal.mem_toZFSet_iff.mp hz
          rw [hS₁ zL hz, hS₂ zL hz, ← hφ_split zL ws₁, ← hφ_split zL ws₂]
          have hps' : ∀ k : Fin (m + 1), ∀ o (ho : o < Ordinal.omega 1),
              π o ho (Fin.snoc (α := fun _ ↦ LClass a) ps zL k) =
                Fin.snoc (α := fun _ ↦ LClass a) ps zL k := by
            intro k o ho
            refine Fin.lastCases ?_ (fun j ↦ ?_) k
            · simp only [Fin.snoc_last]
              apply Subtype.ext
              have hzeq : zL = ⟨ξ.toZFSet, hL.toZFSet_mem ξ⟩ :=
                Subtype.ext hzEq.symm
              rw [hzeq, ← toZFSet_embOrd (π o ho) ξ, hπ_fix_lt o ho ξ hξκ]
            · simp only [Fin.snoc_castSucc]; exact hps j o ho
          exact ih (Fin.snoc (α := fun _ ↦ LClass a) ps zL) hps' φ_split γ hγm hγ1
        · exact ⟨fun h ↦ (hz (hsub1 h)).elim, fun h ↦ (hz (hsub2 h)).elim⟩
      -- Step C: apply `π 1` to `compDefF` on `S₁` and `S₂` and instantiate at `κ ∈ (π 1 κ).1`!
      let κL : LClass a := ⟨κ.toZFSet, hL.toZFSet_mem κ⟩
      have hκ_mem1 : κ.toZFSet ∈ (π 1 h1ω κL).1 := by
        rw [hπ1 h1ω, ← toZFSet_embOrd i κ]
        exact Ordinal.toZFSet_mem_toZFSet_iff.mpr hi_crit
      have hdef1 : compDefF.Realize Empty.elim (Fin.append (Fin.append ![κL, S₁] ps) ws₁) :=
        (hcompDef_real κL S₁ ps ws₁).mpr hS₁
      have hdef2 : compDefF.Realize Empty.elim (Fin.append (Fin.append ![κL, S₂] ps) ws₂) :=
        (hcompDef_real κL S₂ ps ws₂).mpr hS₂
      have hmap_comp (S : LClass a) (ws : Fin n → LClass a) :
          π 1 h1ω ∘ Fin.append (Fin.append ![κL, S] ps) ws =
            Fin.append (Fin.append ![π 1 h1ω κL, π 1 h1ω S] ps) (π 1 h1ω ∘ ws) := by
        funext k
        refine Fin.addCases (fun u ↦ ?_) (fun v ↦ ?_) k
        · refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) u
          · fin_cases a <;> simp [Fin.append_left]
          · simp [Fin.append_left, Fin.append_right, hps b 1 h1ω]
        · simp [Fin.append_right]
      have hc0 : π 1 h1ω ∘ Empty.elim = Empty.elim := funext fun u ↦ u.elim
      have h1' := (π 1 h1ω).map_boundedFormula compDefF Empty.elim
        (Fin.append (Fin.append ![κL, S₁] ps) ws₁) |>.mpr hdef1
      rw [hc0, hmap_comp, hcompDef_real] at h1'
      have h2' := (π 1 h1ω).map_boundedFormula compDefF Empty.elim
        (Fin.append (Fin.append ![κL, S₂] ps) ws₂) |>.mpr hdef2
      rw [hc0, hmap_comp, hcompDef_real] at h2'
      have hws1_shift : π 1 h1ω ∘ ws₁ =
          fun j ↦ (⟨(κSeq (β j)).toZFSet, hL.toZFSet_mem _⟩ : LClass a) := by
        funext j; change π 1 h1ω ⟨(κSeq (γ j)).toZFSet, hL.toZFSet_mem _⟩ = _
        rw [hπ_κSeq 1 h1ω (γ j) (hγ1 j), h1γ j]
      have hws2_shift : π 1 h1ω ∘ ws₂ =
          fun j ↦ (⟨(κSeq ((j.1 + 1 : ℕ) : Ordinal.{u})).toZFSet,
            hL.toZFSet_mem _⟩ : LClass a) := by
        funext j; change π 1 h1ω ⟨(κSeq (j.1 : Ordinal.{u})).toZFSet, hL.toZFSet_mem _⟩ = _
        rw [hπ_κSeq 1 h1ω (j.1 : Ordinal.{u}) (hnat_lt_ω1 j.1)]
        have hadd' : (1 : Ordinal.{u}) + (j.1 : Ordinal.{u}) = ((j.1 + 1 : ℕ) : Ordinal.{u}) := by
          simpa [Nat.add_comm] using (Nat.cast_add 1 j.1).symm
        rw [hadd']
      have hcons_nat :
          Fin.cons (α := fun _ ↦ LClass a) κL
            (fun j : Fin n ↦ ⟨(κSeq ((j.1 + 1 : ℕ) : Ordinal.{u})).toZFSet, hL.toZFSet_mem _⟩) =
          (fun r : Fin (n + 1) ↦
            (⟨(κSeq (r.1 : Ordinal.{u})).toZFSet, hL.toZFSet_mem _⟩ : LClass a)) := by
        funext r
        refine Fin.cases ?_ (fun j ↦ ?_) r
        · simp [κL, hκ0]
        · simp
      have hiff1 := h1' κL hκ_mem1
      have hiff2 := h2' κL hκ_mem1
      rw [hws1_shift] at hiff1
      rw [hws2_shift, hcons_nat] at hiff2
      have hS_iff : (κL.1 ∈ (π 1 h1ω S₁).1) ↔ (κL.1 ∈ (π 1 h1ω S₂).1) := by rw [hS_eq]
      exact hstepA.trans (hiff1.symm.trans (hS_iff.trans hiff2))
  -- Package into the final statement for `μ, H`!
  refine ⟨μ, H, hH_card, fun {m n} ps hps φ α β hαm hβm hαH hβH ↦ ?_⟩
  have hps_fix : ∀ k, ∀ o (ho : o < Ordinal.omega 1), π o ho (ps k) = ps k := by
    intro k o ho
    apply Subtype.ext
    rcases hps k with hsub | hμeq
    · exact emb_eq_self_of_subset_vonNeumann_omega0 (π o ho) hsub (ps k).2
    · have hEq : ps k = ⟨μ.toZFSet, hL.toZFSet_mem μ⟩ := Subtype.ext hμeq
      conv_lhs => rw [hEq]
      rw [← toZFSet_embOrd (π o ho) μ, (hG o ho).fix_good ν hν, ← hμeq]
  choose zα hzα using hαH
  choose zβ hzβ using hβH
  let α' : Fin n → Ordinal.{u} := fun r ↦ (Ordinal.ToType.toOrd (zα r)).1
  let β' : Fin n → Ordinal.{u} := fun r ↦ (Ordinal.ToType.toOrd (zβ r)).1
  have hα'm : StrictMono α' := fun r1 r2 hr ↦ by
    have h1 : embH (zα r1) < embH (zα r2) := by rw [hzα r1, hzα r2]; exact hαm hr
    exact Ordinal.ToType.mk.symm.strictMono (hembH_mono.lt_iff_lt.mp h1)
  have hβ'm : StrictMono β' := fun r1 r2 hr ↦ by
    have h1 : embH (zβ r1) < embH (zβ r2) := by rw [hzβ r1, hzβ r2]; exact hβm hr
    exact Ordinal.ToType.mk.symm.strictMono (hembH_mono.lt_iff_lt.mp h1)
  have hαEq : (fun r ↦ (⟨(Ordinal.ToType.toOrd (α r)).1.toZFSet,
      toZFSet_mem_relConstructibleClass _ _⟩ : LClass a)) =
      fun r ↦ ⟨(κSeq (α' r)).toZFSet, hL.toZFSet_mem _⟩ := by
    funext r; apply Subtype.ext
    rw [← hzα r]; simp [embH, α']
  have hβEq : (fun r ↦ (⟨(Ordinal.ToType.toOrd (β r)).1.toZFSet,
      toZFSet_mem_relConstructibleClass _ _⟩ : LClass a)) =
      fun r ↦ ⟨(κSeq (β' r)).toZFSet, hL.toZFSet_mem _⟩ := by
    funext r; apply Subtype.ext
    rw [← hzβ r]; simp [embH, β']
  rw [hαEq, hβEq]
  exact (hind n ps hps_fix φ α' hα'm (fun r ↦ (Ordinal.ToType.toOrd (zα r)).2)).trans
    (hind n ps hps_fix φ β' hβ'm (fun r ↦ (Ordinal.ToType.toOrd (zβ r)).2)).symm

end SilverIndiscernibles

end Descriptive
