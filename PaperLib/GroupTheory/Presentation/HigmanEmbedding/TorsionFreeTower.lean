module

public import PaperLib.GroupTheory.Presentation.HigmanEmbedding.Arithmetic
public import Mathlib.GroupTheory.Torsion

import PaperLib.GroupTheory.GraphOfGroups.TorsionFree
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Basic
import PaperLib.GroupTheory.Presentation.FinitelyPresented.Extension
import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.HNNExtension

/-!
# Torsion-Free Partial-Automorphism Closure Theorem

Torsion-free refinement of the benign partial-automorphism closure theorem from
`PaperLib.GroupTheory.Presentation.HigmanEmbedding.Arithmetic`: given a torsion-free finitely
presented group `G`, a finitely generated subgroup `S₀ ≤ G`, and finitely many partial
automorphisms `(A i, B i, θ i)` where `A i, B i ≤ G` admit torsion-free finitely presented
benignness witnesses and `θ i : MulAut G` satisfies `(A i).map (θ i).toMonoidHom = B i`, the
partial-automorphism closure `HigmanEmbedding.partialAutClosure S₀ A B θ` admits a torsion-free
finitely presented benignness witness (`HigmanEmbedding.partialAutClosure_torsionFree`).

## Main declarations

* `HigmanEmbedding.exists_single_partialAut_torsionFree_ext`: single-step torsion-free finitely
  presented HNN/amalgam extension realizing a partial automorphism `θ : A ≃ B` while isolating an
  invariant subgroup `S`.
* `HigmanEmbedding.exists_tower_partialAut_torsionFree_ext`: iterated finite-tower torsion-free
  finitely presented extension over `(A i, B i, θ i)_{i < k}`.
* `HigmanEmbedding.partialAutClosure_torsionFree`: torsion-free benignness of
  `HigmanEmbedding.partialAutClosure S₀ A B θ`.
-/

public section

universe u

namespace HigmanEmbedding

section TorsionFreeTower

private lemma fg_sup_subgroup_tf {G : Type*} [Group G] {H K : Subgroup G}
    (hH : Group.FG H) (hK : Group.FG K) : Group.FG ↥(H ⊔ K) := by
  classical
  obtain ⟨S, hS⟩ := Subgroup.isMulFG_iff.mp hH; obtain ⟨T, hT⟩ := Subgroup.isMulFG_iff.mp hK
  exact Subgroup.isMulFG_iff.mpr ⟨S ∪ T, by rw [Finset.coe_union, Subgroup.closure_union, hS, hT]⟩

private lemma comap_eq_of_inf_eq_map_tf {G K : Type*} [Group G] [Group K]
    {ι : G →* K} (hι : Function.Injective ι) {H : Subgroup G} {L : Subgroup K}
    (hEq : ι.range ⊓ L = H.map ι) : L.comap ι = H := by
  ext g; refine ⟨fun hg ↦ ?_, fun hg ↦ (hEq.ge ⟨g, hg, rfl⟩).2⟩
  obtain ⟨g', hg', hgg'⟩ : ι g ∈ H.map ι := hEq ▸ ⟨⟨g, rfl⟩, hg⟩; exact hι hgg' ▸ hg'

private lemma mem_map_iff_of_injective_tf {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) (K : Subgroup G) (g : G) : f g ∈ K.map f ↔ g ∈ K :=
  ⟨by rintro ⟨x, hx, hEq⟩; exact hf hEq ▸ hx, fun hg ↦ ⟨g, hg, rfl⟩⟩

private lemma list_map_not_isChain_split_tf {α β : Type*} {f : α → β} {R : β → β → Prop}
    {l : List α} (h : ¬ (l.map f).IsChain R) :
    ∃ l₁ a b l₂, l = l₁ ++ a :: b :: l₂ ∧ ¬ R (f a) (f b) := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at h; push Not at h
  obtain ⟨a', b', l₁', l₂', hl'Eq, hbad⟩ := h
  have hlen : l.length = l₁'.length + (l₂'.length + 2) := by
    have := congrArg List.length hl'Eq; simp at this; omega
  let l₁ := l.take l₁'.length; let rest := l.drop l₁'.length
  have hrest_len : 2 ≤ rest.length := by simp [rest]; omega
  rcases hrest : rest with _ | ⟨a, _ | ⟨b, l₂⟩⟩
  · simp [hrest] at hrest_len
  · simp [hrest] at hrest_len
  have hlEq : l = l₁ ++ a :: b :: l₂ := by rw [← hrest]; exact (List.take_append_drop _ _).symm
  have hmapEq := congrArg (List.map f) hlEq; simp only [List.map_append, List.map_cons] at hmapEq
  have hlen1 : (l₁.map f).length = l₁'.length := by simp [l₁]; omega
  have htail : f a :: f b :: l₂.map f = a' :: b' :: l₂' := by
    simpa [List.drop_append, hlen1] using congrArg (List.drop l₁'.length) (hmapEq.symm.trans hl'Eq)
  obtain ⟨ha', hb', -⟩ := by simpa using htail
  exact ⟨l₁, a, b, l₂, hlEq, ha' ▸ hb' ▸ hbad⟩

private lemma hnn_word_mem_of_sup_tf {G H : Type*} [Group G] [Group H]
    (ιH : G →* H) {U V : Subgroup H} (φ : U ≃* V) (S : Subgroup G) :
    let ιP : G →* HNNExtension H U V φ := HNNExtension.of.comp ιH
    let t : HNNExtension H U V φ := HNNExtension.t (φ := φ)
    ∀ x ∈ S.map ιP ⊔ Subgroup.zpowers t,
      ∃ (h : G) (l : List (ℤˣ × G)), h ∈ S ∧ (∀ p ∈ l, p.2 ∈ S) ∧
        ιP h * (l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod = x := by
  intro ιP t x hx
  let evalW : G → List (ℤˣ × G) → HNNExtension H U V φ :=
    fun h l ↦ ιP h * (l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod
  have hmulW : ∀ (h₁ h₂ : G) (l₁ l₂ : List (ℤˣ × G)),
      h₁ ∈ S → h₂ ∈ S → (∀ p ∈ l₁, p.2 ∈ S) → (∀ p ∈ l₂, p.2 ∈ S) →
      ∃ h l, h ∈ S ∧ (∀ p ∈ l, p.2 ∈ S) ∧ evalW h l = evalW h₁ l₁ * evalW h₂ l₂ := by
    intro h₁ h₂ l₁ l₂ hh₁ hh₂ hl₁ hl₂
    rcases l₁.eq_nil_or_concat with rfl | ⟨l₁', ⟨u, g⟩, rfl⟩
    · exact ⟨h₁ * h₂, l₂, S.mul_mem hh₁ hh₂, hl₂, by simp [evalW, map_mul, mul_assoc]⟩
    · refine ⟨h₁, l₁' ++ (u, g * h₂) :: l₂, hh₁, fun p hp ↦ ?_, by
        simp only [evalW, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
          List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul, mul_assoc]⟩
      simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      · exact hl₁ p (by simp [hp])
      · exact S.mul_mem (hl₁ (u, g) (by simp)) hh₂
      · exact hl₂ p hp
  let W : Subgroup (HNNExtension H U V φ) :=
    { carrier := {x | ∃ (h : G) (l : List (ℤˣ × G)), h ∈ S ∧ (∀ p ∈ l, p.2 ∈ S) ∧ evalW h l = x}
      one_mem' := ⟨1, [], S.one_mem, by simp, by simp [evalW]⟩
      mul_mem' := by
        rintro _ _ ⟨h₁, l₁, hh₁, hl₁, rfl⟩ ⟨h₂, l₂, hh₂, hl₂, rfl⟩
        exact hmulW h₁ h₂ l₁ l₂ hh₁ hh₂ hl₁ hl₂
      inv_mem' := by
        rintro _ ⟨h, l, hh, hl, rfl⟩
        have hstep : ∀ l : List (ℤˣ × G), (∀ p ∈ l, p.2 ∈ S) → ∃ h' l', h' ∈ S ∧
            (∀ p ∈ l', p.2 ∈ S) ∧
              evalW h' l' = ((l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod)⁻¹ := by
          intro l; induction l with
          | nil => intro _; exact ⟨1, [], S.one_mem, by simp, by simp [evalW]⟩
          | cons p rest ih =>
            intro hpr; rcases p with ⟨u, g⟩
            obtain ⟨h', l', hh', hl', hEq⟩ := ih (fun q hq ↦ hpr q (List.mem_cons_of_mem _ hq))
            have h1 : evalW g⁻¹ [(-u, 1)] = (t ^ (u : ℤ) * ιP g)⁻¹ := by
              simp [evalW, mul_inv_rev, zpow_neg]
            obtain ⟨h'', l'', hh'', hl'', hEq''⟩ := hmulW h' g⁻¹ l' [(-u, 1)] hh'
              (S.inv_mem (hpr (u, g) List.mem_cons_self)) hl' (by simp)
            exact ⟨h'', l'', hh'', hl'', by rw [hEq'', hEq, h1]; simp [mul_inv_rev]⟩
        obtain ⟨h', l', hh', hl', hEq⟩ := hstep l hl
        obtain ⟨h'', l'', hh'', hl'', hEq''⟩ := hmulW h' h⁻¹ l' [] hh' (S.inv_mem hh) hl' (by simp)
        exact ⟨h'', l'', hh'', hl'', by rw [hEq'', hEq]; simp [evalW, mul_inv_rev]⟩ }
  exact (sup_le (by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, [], hs, by simp, by simp [evalW]⟩)
    (Subgroup.zpowers_le.mpr ⟨1, [(1, 1)], S.one_mem, by simp, by simp [evalW]⟩) :
      S.map ιP ⊔ Subgroup.zpowers t ≤ W) hx

private lemma hnn_inf_of_range_sup_zpowers_eq_tf {G H : Type*} [Group G] [Group H]
    {ιH : G →* H} {U V : Subgroup H} (φ : U ≃* V) {A B S : Subgroup G} {θ : MulAut G}
    (hUA : ∀ g : G, ιH g ∈ U ↔ g ∈ A) (hVB : ∀ g : G, ιH g ∈ V ↔ g ∈ B)
    (hφA : ∀ (g : G) (hg : g ∈ A), (φ ⟨ιH g, (hUA g).mpr hg⟩ : H) = ιH (θ g))
    (hφB : ∀ (g : G) (hg : g ∈ B), (φ.symm ⟨ιH g, (hVB g).mpr hg⟩ : H) = ιH (θ⁻¹ g))
    (hSA : (S ⊓ A).map θ.toMonoidHom ≤ S) (hSB : (S ⊓ B).map θ⁻¹.toMonoidHom ≤ S) :
    let ιP : G →* HNNExtension H U V φ := HNNExtension.of.comp ιH
    ιP.range ⊓ (S.map ιP ⊔ Subgroup.zpowers (HNNExtension.t (φ := φ))) = S.map ιP := by
  classical
  intro ιP; let t : HNNExtension H U V φ := HNNExtension.t (φ := φ)
  let evalW : G → List (ℤˣ × G) → HNNExtension H U V φ :=
    fun h l ↦ ιP h * (l.map fun p ↦ t ^ (p.1 : ℤ) * ιP p.2).prod
  have hred : ∀ (n : ℕ) (h : G) (l : List (ℤˣ × G)), l.length = n → h ∈ S →
      (∀ p ∈ l, p.2 ∈ S) → evalW h l ∈ ιP.range → evalW h l ∈ S.map ιP := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h l hlen hh hl hrange
      let l' : List (ℤˣ × H) := l.map fun p ↦ (p.1, ιH p.2)
      by_cases hch : l'.IsChain (fun a b ↦ a.2 ∈ HNNExtension.toSubgroup U V a.1 → a.1 = b.1)
      · let w : HNNExtension.NormalWord.ReducedWord H U V := ⟨ιH h, l', hch⟩
        have hwprod : w.prod φ = evalW h l := by
          simp only [w, HNNExtension.NormalWord.ReducedWord.prod, evalW, l', List.map_map]; rfl
        have hlnil : l = [] := List.map_eq_nil_iff.mp <|
          HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ w
            (by obtain ⟨g, hg⟩ := hrange; exact ⟨ιH g, hg.trans hwprod.symm⟩)
        subst hlnil; simpa [evalW] using ⟨h, hh, rfl⟩
      · obtain ⟨l₁, ⟨u₁, g₁⟩, ⟨u₂, g₂⟩, l₂, hlEq, hbad⟩ := list_map_not_isChain_split_tf hch
        push Not at hbad; obtain ⟨hg1_mem, hu12⟩ := hbad
        have hg1S : g₁ ∈ S := hl (u₁, g₁) (by simp [hlEq])
        have hg2S : g₂ ∈ S := hl (u₂, g₂) (by simp [hlEq])
        have hpinch : ∃ g' ∈ S, (t ^ (u₁ : ℤ) * ιP g₁) * (t ^ (u₂ : ℤ) * ιP g₂) = ιP g' := by
          rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
            rcases Int.units_eq_one_or u₂ with rfl | rfl
          · exact (hu12 rfl).elim
          · have hg1A : g₁ ∈ A := (hUA g₁).mp hg1_mem
            refine ⟨θ g₁ * g₂, S.mul_mem (hSA ⟨g₁, ⟨hg1S, hg1A⟩, rfl⟩) hg2S, ?_⟩
            have hc := HNNExtension.equiv_eq_conj (φ := φ) ⟨ιH g₁, (hUA g₁).mpr hg1A⟩
            rw [hφA g₁ hg1A] at hc
            simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg, map_mul]
            rw [show t * ιP g₁ * (t⁻¹ * ιP g₂) = (t * HNNExtension.of (ιH g₁) * t⁻¹) * ιP g₂ by
              simp [ιP, t, mul_assoc], ← hc]; rfl
          · have hg1B : g₁ ∈ B := (hVB g₁).mp hg1_mem
            refine ⟨θ⁻¹ g₁ * g₂, S.mul_mem (hSB ⟨g₁, ⟨hg1S, hg1B⟩, rfl⟩) hg2S, ?_⟩
            have hc := HNNExtension.equiv_symm_eq_conj (φ := φ) ⟨ιH g₁, (hVB g₁).mpr hg1B⟩
            rw [hφB g₁ hg1B] at hc
            simp only [Units.val_one, Units.val_neg, zpow_one, zpow_neg, map_mul]
            rw [show t⁻¹ * ιP g₁ * (t * ιP g₂) = (t⁻¹ * HNNExtension.of (ιH g₁) * t) * ιP g₂ by
              simp [ιP, t, mul_assoc], ← hc]; rfl
          · exact (hu12 rfl).elim
        obtain ⟨g', hg'S, hpinchEq⟩ := hpinch
        rcases l₁.eq_nil_or_concat with rfl | ⟨l₁', ⟨u₀, g₀⟩, rfl⟩
        · have heval_eq : evalW (h * g') l₂ = evalW h l := by
            simp only [hlEq, evalW, List.nil_append, List.map_cons, List.prod_cons, map_mul]
            rw [← hpinchEq]; group
          rw [← heval_eq] at hrange ⊢
          exact ih l₂.length (by simp [hlEq] at hlen; omega) (h * g') l₂ rfl
            (S.mul_mem hh hg'S) (fun p hp ↦ hl p (by simp [hlEq, hp])) hrange
        · let lNew := l₁' ++ (u₀, g₀ * g') :: l₂
          have heval_eq : evalW h lNew = evalW h l := by
            simp only [lNew, hlEq, evalW, List.concat_eq_append, List.map_append, List.map_cons,
              List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, mul_one, map_mul]
            rw [← hpinchEq]; group
          rw [← heval_eq] at hrange ⊢
          refine ih lNew.length (by simp [lNew, hlEq] at hlen ⊢; omega) h lNew rfl hh ?_ hrange
          intro p hp; simp only [lNew, List.mem_append, List.mem_cons] at hp
          rcases hp with hp | rfl | hp
          · exact hl p (by simp [hlEq, hp])
          · exact S.mul_mem (hl (u₀, g₀) (by simp [hlEq])) hg'S
          · exact hl p (by simp [hlEq, hp])
  refine le_antisymm ?_ (le_inf (Subgroup.map_le_range _ _) le_sup_left)
  rintro x ⟨hxR, hxSup⟩; obtain ⟨h, l, hh, hl, rfl⟩ := hnn_word_mem_of_sup_tf ιH φ S x hxSup
  exact hred l.length h l rfl hh hl hxR

private lemma conj_hnn_mem_iff_tf {G K H : Type*} [Group G] [Group K] [Group H]
    (L : Subgroup K) {ι : G →* K} (hι : Function.Injective ι) {A : Subgroup G}
    (hC : L.comap ι = A) {e : HNNExtension K L L (MulEquiv.refl L) →* H}
    (he : Function.Injective e) (g : G) :
    let ιH : G →* H := e.comp (HNNExtension.of.comp ι)
    let u : H := e (HNNExtension.t (φ := MulEquiv.refl L))
    ιH g ∈ ιH.range.map (MulAut.conj u⁻¹).toMonoidHom ↔ g ∈ A := by
  intro ιH u; let j : G →* HNNExtension K L L (MulEquiv.refl L) := HNNExtension.of.comp ι
  have hj : Function.Injective j := (HNNExtension.of_injective (φ := MulEquiv.refl L)).comp hι
  have hinf := HNNExtension.of_range_inf_conj_of_range L ι; rw [hC] at hinf
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, hEq⟩
    have h1 : (HNNExtension.t (φ := MulEquiv.refl L))⁻¹ * j a * HNNExtension.t = j g :=
      he (by simpa [u, ιH, j, MulAut.conj_apply] using hEq)
    exact (mem_map_iff_of_injective_tf hj A g).mp <|
      hinf ▸ ⟨⟨g, rfl⟩, j a, ⟨a, rfl⟩, by simpa [MulAut.conj_apply] using h1⟩
  · intro hgA; obtain ⟨_, ⟨a, rfl⟩, hEq⟩ := (hinf.ge ⟨g, hgA, rfl⟩).2
    exact ⟨ιH a, ⟨a, rfl⟩, by simpa [u, ιH, MulAut.conj_apply] using congrArg e hEq⟩

/-- Single-step torsion-free partial-automorphism extension: given a finitely presented group `G`,
subgroups `A, B ≤ G` with torsion-free finitely presented benignness witnesses related by
`θ : MulAut G`, and a `θ`-invariant subgroup `S ≤ G`, embeds `G` into a torsion-free finitely
presented group `P` with a stable letter `tP` conjugating `A` to `B` via `θ` and isolating `S` as
`ιP.range ⊓ (S.map ιP ⊔ Subgroup.zpowers tP)`. -/
theorem exists_single_partialAut_torsionFree_ext {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] (A B S : Subgroup G) (θ : MulAut G)
    (hA : ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
      (ι : G →* K) (L : Subgroup K),
      Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = A.map ι)
    (hB : ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
      (ι : G →* K) (L : Subgroup K),
      Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = B.map ι)
    (hθ : A.map θ.toMonoidHom = B)
    (hSA : (S ⊓ A).map θ.toMonoidHom ≤ S) (hSB : (S ⊓ B).map θ⁻¹.toMonoidHom ≤ S) :
    ∃ (P : Type u) (_ : Group P) (_ : Group.IsFinitelyPresented P) (_ : IsMulTorsionFree P)
      (ιP : G →* P) (tP : P),
      Function.Injective ιP ∧ (∀ g ∈ A, tP * ιP g * tP⁻¹ = ιP (θ g)) ∧
      (∀ g ∈ B, tP⁻¹ * ιP g * tP = ιP (θ⁻¹ g)) ∧
      ιP.range ⊓ (S.map ιP ⊔ Subgroup.zpowers tP) = S.map ιP := by
  have := Group.IsFinitelyPresented.fg G
  obtain ⟨K₁, _, _, hTF₁, ι₁, L₁, hι₁, hL₁, hEq₁⟩ := hA
  obtain ⟨K₂, _, _, hTF₂, ι₂, L₂, hι₂, hL₂, hEq₂⟩ := hB
  have hC₁ : L₁.comap ι₁ = A := comap_eq_of_inf_eq_map_tf hι₁ hEq₁
  have hC₂ : L₂.comap ι₂ = B := comap_eq_of_inf_eq_map_tf hι₂ hEq₂
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₁)
  have := Group.IsFinitelyPresented.hnnExtension (MulEquiv.refl L₂)
  have : IsMulTorsionFree (HNNExtension K₁ L₁ L₁ (MulEquiv.refl L₁)) :=
    HNNExtension.isMulTorsionFree
  have : IsMulTorsionFree (HNNExtension K₂ L₂ L₂ (MulEquiv.refl L₂)) :=
    HNNExtension.isMulTorsionFree
  let j₁ : G →* HNNExtension K₁ L₁ L₁ (MulEquiv.refl L₁) := HNNExtension.of.comp ι₁
  let j₂ : G →* HNNExtension K₂ L₂ L₂ (MulEquiv.refl L₂) := HNNExtension.of.comp ι₂
  have hj₁ : Function.Injective j₁ := (HNNExtension.of_injective (φ := MulEquiv.refl L₁)).comp hι₁
  have hj₂ : Function.Injective j₂ := (HNNExtension.of_injective (φ := MulEquiv.refl L₂)).comp hι₂
  let H := Group.AmalgProd j₁ j₂; have := Group.IsFinitelyPresented.amalgProd j₁ j₂
  have : IsMulTorsionFree H :=
    Group.IsPushoutSquare.isMulTorsionFree hj₁ hj₂ (Group.AmalgProd.isPushoutSquare j₁ j₂)
  let inlH := Group.AmalgProd.inl j₁ j₂; let inrH := Group.AmalgProd.inr j₁ j₂
  have hinlH : Function.Injective inlH := Group.AmalgProd.inl_injective hj₁ hj₂
  have hinrH : Function.Injective inrH := Group.AmalgProd.inr_injective hj₁ hj₂
  let ιH : G →* H := inlH.comp j₁; have hιH : Function.Injective ιH := hinlH.comp hj₁
  have hιH_eq : ιH = inrH.comp j₂ := Group.AmalgProd.inl_comp j₁ j₂
  let u : H := inlH (HNNExtension.t (φ := MulEquiv.refl L₁))
  let v : H := inrH (HNNExtension.t (φ := MulEquiv.refl L₂))
  let U : Subgroup H := ιH.range.map (MulAut.conj u⁻¹).toMonoidHom
  let V : Subgroup H := ιH.range.map (MulAut.conj v⁻¹).toMonoidHom
  let eU : G ≃* U := (MonoidHom.ofInjective ((MulAut.conj u⁻¹).injective.comp hιH)).trans
    (MulEquiv.subgroupCongr (MonoidHom.range_comp _ _))
  let eV : G ≃* V := (MonoidHom.ofInjective ((MulAut.conj v⁻¹).injective.comp hιH)).trans
    (MulEquiv.subgroupCongr (MonoidHom.range_comp _ _))
  let φ : U ≃* V := (eU.symm.trans θ).trans eV
  have hU_fg : Group.FG U := Group.fg_of_surjective (f := eU.toMonoidHom) eU.surjective
  have := Group.IsFinitelyPresented.hnnExtension φ
  have hUA : ∀ g : G, ιH g ∈ U ↔ g ∈ A := fun g ↦ conj_hnn_mem_iff_tf L₁ hι₁ hC₁ hinlH g
  have hVB : ∀ g : G, ιH g ∈ V ↔ g ∈ B := fun g ↦ by
    have := conj_hnn_mem_iff_tf L₂ hι₂ hC₂ hinrH g; rwa [← hιH_eq] at this
  have hu_fix : ∀ g ∈ A, (eU g : H) = ιH g := fun g hgA ↦ by
    change u⁻¹ * ιH g * u = ιH g
    simpa [u, ιH, j₁] using congrArg inlH
      (HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L₁) ⟨ι₁ g, hC₁.ge hgA⟩).symm
  have hv_fix : ∀ g ∈ B, (eV g : H) = ιH g := fun g hgB ↦ by
    change v⁻¹ * ιH g * v = ιH g
    simpa [v, hιH_eq, j₂] using congrArg inrH
      (HNNExtension.equiv_symm_eq_conj (φ := MulEquiv.refl L₂) ⟨ι₂ g, hC₂.ge hgB⟩).symm
  have hφA : ∀ (g : G) (hg : g ∈ A), (φ ⟨ιH g, (hUA g).mpr hg⟩ : H) = ιH (θ g) := fun g hgA ↦ by
    have hsymm : eU.symm ⟨ιH g, (hUA g).mpr hgA⟩ = g :=
      eU.injective (Subtype.ext ((congrArg Subtype.val (eU.apply_symm_apply _)).trans
        (hu_fix g hgA).symm))
    change (eV (θ (eU.symm ⟨ιH g, (hUA g).mpr hgA⟩)) : H) = ιH (θ g)
    rw [hsymm]; exact hv_fix (θ g) (hθ ▸ ⟨g, hgA, rfl⟩)
  have hφB : ∀ (g : G) (hg : g ∈ B), (φ.symm ⟨ιH g, (hVB g).mpr hg⟩ : H) = ιH (θ⁻¹ g) := by
    intro g hgB
    have hθinvA : θ⁻¹ g ∈ A := by
      obtain ⟨a, haA, haEq⟩ := (hθ ▸ hgB : g ∈ A.map θ.toMonoidHom)
      exact (show θ⁻¹ g = a by simp [← haEq]) ▸ haA
    have h2 : φ ⟨ιH (θ⁻¹ g), (hUA _).mpr hθinvA⟩ = ⟨ιH g, (hVB g).mpr hgB⟩ :=
      Subtype.ext ((hφA (θ⁻¹ g) hθinvA).trans (by simp))
    exact congrArg Subtype.val ((congrArg φ.symm h2).symm.trans (φ.symm_apply_apply _))
  exact ⟨HNNExtension H U V φ, inferInstance, inferInstance, HNNExtension.isMulTorsionFree,
    HNNExtension.of.comp ιH, HNNExtension.t (φ := φ),
    (HNNExtension.of_injective (φ := φ)).comp hιH,
    fun g hgA ↦ by
      have hc := (HNNExtension.equiv_eq_conj (φ := φ) ⟨ιH g, (hUA g).mpr hgA⟩).symm
      rw [hφA g hgA] at hc; exact hc,
    fun g hgB ↦ by
      have hc := (HNNExtension.equiv_symm_eq_conj (φ := φ) ⟨ιH g, (hVB g).mpr hgB⟩).symm
      rw [hφB g hgB] at hc; exact hc,
    hnn_inf_of_range_sup_zpowers_eq_tf φ hUA hVB hφA hφB hSA hSB⟩

/-- Iterated torsion-free partial-automorphism extension over a finite family
`(A i, B i, θ i)_{i < k}`: embeds a torsion-free finitely presented group `G` into a torsion-free
finitely presented group `Q` with stable letters `τ : Fin k → Q` realizing each partial
automorphism `θ i : A i ≃ B i` and isolating any `θ`-invariant subgroup `S` as
`ιQ.range ⊓ (S.map ιQ ⊔ Subgroup.closure (Set.range τ))`. -/
theorem exists_tower_partialAut_torsionFree_ext {G : Type u} [Group G]
    [Group.IsFinitelyPresented G] [IsMulTorsionFree G] (S : Subgroup G) :
    ∀ {k : ℕ} (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G),
      (∀ i, ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
        (ι : G →* K) (L : Subgroup K),
        Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = (A i).map ι) →
      (∀ i, ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K) (_ : IsMulTorsionFree K)
        (ι : G →* K) (L : Subgroup K),
        Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = (B i).map ι) →
      (∀ i, (A i).map (θ i).toMonoidHom = B i) →
      (∀ i, (S ⊓ A i).map (θ i).toMonoidHom ≤ S) →
      (∀ i, (S ⊓ B i).map (θ i)⁻¹.toMonoidHom ≤ S) →
      ∃ (Q : Type u) (_ : Group Q) (_ : Group.IsFinitelyPresented Q) (_ : IsMulTorsionFree Q)
        (ιQ : G →* Q) (τ : Fin k → Q),
        Function.Injective ιQ ∧
        (∀ i, ∀ g ∈ A i, τ i * ιQ g * (τ i)⁻¹ = ιQ (θ i g)) ∧
        (∀ i, ∀ g ∈ B i, (τ i)⁻¹ * ιQ g * τ i = ιQ ((θ i)⁻¹ g)) ∧
        ιQ.range ⊓ (S.map ιQ ⊔ Subgroup.closure (Set.range τ)) = S.map ιQ
  | 0, _, _, _, _, _, _, _, _ =>
    ⟨G, inferInstance, inferInstance, inferInstance, MonoidHom.id G, Fin.elim0,
      Function.injective_id, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by
      rw [MonoidHom.range_eq_top.mpr Function.surjective_id, Set.range_eq_empty,
        Subgroup.closure_empty, sup_bot_eq, top_inf_eq, Subgroup.map_id]⟩
  | k + 1, A, B, θ, hA, hB, hθ, hSA, hSB => by
    have := Group.IsFinitelyPresented.fg G
    obtain ⟨Q₁, _, _, hTF₁, ι₁, τ₁, hι₁, hrelA₁, hrelB₁, hinf₁⟩ :=
      exists_tower_partialAut_torsionFree_ext S (Fin.init A) (Fin.init B) (Fin.init θ)
        (fun i ↦ hA i.castSucc) (fun i ↦ hB i.castSucc) (fun i ↦ hθ i.castSucc)
        (fun i ↦ hSA i.castSucc) (fun i ↦ hSB i.castSucc)
    obtain ⟨Q₂, _, _, hTF₂, ι₂, t₂, hι₂, hrelA₂, hrelB₂, hinf₂⟩ :=
      exists_single_partialAut_torsionFree_ext (A (Fin.last k)) (B (Fin.last k)) S
        (θ (Fin.last k)) (hA (Fin.last k)) (hB (Fin.last k)) (hθ (Fin.last k))
        (hSA (Fin.last k)) (hSB (Fin.last k))
    let Q := Group.AmalgProd ι₁ ι₂; have := Group.IsFinitelyPresented.amalgProd ι₁ ι₂
    have hTFQ : IsMulTorsionFree Q :=
      Group.IsPushoutSquare.isMulTorsionFree hι₁ hι₂ (Group.AmalgProd.isPushoutSquare ι₁ ι₂)
    let inlQ := Group.AmalgProd.inl ι₁ ι₂; let inrQ := Group.AmalgProd.inr ι₁ ι₂
    let ιQ : G →* Q := inlQ.comp ι₁
    have hιQ : Function.Injective ιQ := (Group.AmalgProd.inl_injective hι₁ hι₂).comp hι₁
    have hιQ_inr : ιQ = inrQ.comp ι₂ := Group.AmalgProd.inl_comp ι₁ ι₂
    let τ : Fin (k + 1) → Q := Fin.snoc (inlQ ∘ τ₁) (inrQ t₂)
    refine ⟨Q, inferInstance, inferInstance, hTFQ, ιQ, τ, hιQ,
      fun i g hg ↦ Fin.lastCases
        (fun hg' ↦ by simpa [τ, hιQ_inr, inrQ] using congrArg inrQ (hrelA₂ g hg'))
        (fun j hg' ↦ by simpa [τ, ιQ, inlQ, Fin.init] using congrArg inlQ (hrelA₁ j g hg')) i hg,
      fun i g hg ↦ Fin.lastCases
        (fun hg' ↦ by simpa [τ, hιQ_inr, inrQ] using congrArg inrQ (hrelB₂ g hg'))
        (fun j hg' ↦ by simpa [τ, ιQ, inlQ, Fin.init] using congrArg inlQ (hrelB₁ j g hg')) i hg,
      ?_⟩
    let D₁ := S.map ι₁ ⊔ Subgroup.closure (Set.range τ₁)
    let D₂ := S.map ι₂ ⊔ Subgroup.zpowers t₂
    have hjoin : S.map ιQ ⊔ Subgroup.closure (Set.range τ) = D₁.map inlQ ⊔ D₂.map inrQ := by
      rw [Subgroup.map_sup, Subgroup.map_sup, Subgroup.map_map, Subgroup.map_map, ← hιQ_inr,
        MonoidHom.map_closure, ← Set.range_comp, Subgroup.zpowers_eq_closure,
        MonoidHom.map_closure, Set.image_singleton]
      rw [show Set.range τ = Set.range (inlQ ∘ τ₁) ∪ {inrQ t₂} by
        ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inr (by simp [τ]))
          (fun j ↦ Or.inl ⟨j, by simp [τ]⟩) i, ?_⟩
        rintro (⟨j, rfl⟩ | rfl)
        · exact ⟨j.castSucc, by simp [τ]⟩
        · exact ⟨Fin.last k, by simp [τ]⟩, Subgroup.closure_union]
      change S.map ιQ ⊔ (Subgroup.closure (Set.range (inlQ ∘ τ₁)) ⊔ Subgroup.closure {inrQ t₂}) = _
      exact le_antisymm
        (sup_le (le_sup_of_le_left le_sup_left)
          (sup_le (le_sup_of_le_left le_sup_right) (le_sup_of_le_right le_sup_right)))
        (sup_le (sup_le le_sup_left (le_sup_of_le_right le_sup_left))
          (sup_le le_sup_left (le_sup_of_le_right le_sup_right)))
    rw [hjoin]
    exact Group.AmalgProd.inf_range_sup_of_le hι₁ hι₂ le_sup_left
      (inf_comm (a := D₁) (b := ι₁.range) ▸ hinf₁.le) le_sup_left
      (inf_comm (a := D₂) (b := ι₂.range) ▸ hinf₂.le)

/-- **Torsion-free partial-automorphism closure**: if `G` is finitely presented and torsion-free,
`S₀` is finitely generated, and `(A i, B i, θ i)` admit torsion-free finitely presented benignness
witnesses with `(A i).map (θ i) = B i`, then `partialAutClosure S₀ A B θ` admits a torsion-free
finitely presented benignness witness. -/
theorem partialAutClosure_torsionFree {G : Type u} [Group G] [Group.IsFinitelyPresented G]
    [IsMulTorsionFree G] {S₀ : Subgroup G} [Group.FG S₀] {k : ℕ}
    (A B : Fin k → Subgroup G) (θ : Fin k → MulAut G)
    (hA : ∀ i, ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (_ : IsMulTorsionFree K) (ι : G →* K) (L : Subgroup K),
      Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = (A i).map ι)
    (hB : ∀ i, ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (_ : IsMulTorsionFree K) (ι : G →* K) (L : Subgroup K),
      Function.Injective ι ∧ Group.FG L ∧ ι.range ⊓ L = (B i).map ι)
    (hθ : ∀ i, (A i).map (θ i).toMonoidHom = B i) :
    ∃ (K : Type u) (_ : Group K) (_ : Group.IsFinitelyPresented K)
      (_ : IsMulTorsionFree K) (ι : G →* K) (L : Subgroup K),
      Function.Injective ι ∧ Group.FG L ∧
      ι.range ⊓ L = (partialAutClosure S₀ A B θ).map ι := by
  classical
  set S := partialAutClosure S₀ A B θ
  obtain ⟨Q, _, _, hTF, ιQ, τ, hιQ, hrelA, hrelB, hinf⟩ :=
    exists_tower_partialAut_torsionFree_ext S A B θ hA hB hθ
      (partialAutClosure_map_le S₀ A B θ) (partialAutClosure_map_inv_le S₀ A B θ)
  let L : Subgroup Q := S₀.map ιQ ⊔ Subgroup.closure (Set.range τ)
  have hLfg : Group.FG L := fg_sup_subgroup_tf inferInstance inferInstance
  refine ⟨Q, inferInstance, inferInstance, hTF, ιQ, L, hιQ, hLfg,
    le_antisymm ((inf_le_inf_left ιQ.range
      (sup_le_sup_right (Subgroup.map_mono (le_partialAutClosure S₀ A B θ)) _)).trans hinf.le) ?_⟩
  have hSL : S ≤ L.comap ιQ := by
    dsimp only [S]; rw [partialAutClosure_def]
    refine sInf_le ⟨fun g hg ↦ Subgroup.mem_sup_left ⟨g, hg, rfl⟩, fun i ↦ ⟨?_, ?_⟩⟩
    · rintro _ ⟨g, ⟨hgL, hgA⟩, rfl⟩
      change ιQ (θ i g) ∈ L; rw [← hrelA i g hgA]
      have hτi : τ i ∈ L := Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩)
      exact L.mul_mem (L.mul_mem hτi hgL) (L.inv_mem hτi)
    · rintro _ ⟨g, ⟨hgL, hgB⟩, rfl⟩
      change ιQ ((θ i)⁻¹ g) ∈ L; rw [← hrelB i g hgB]
      have hτi : τ i ∈ L := Subgroup.mem_sup_right (Subgroup.subset_closure ⟨i, rfl⟩)
      exact L.mul_mem (L.mul_mem (L.inv_mem hτi) hgL) hτi
  exact le_inf (Subgroup.map_le_range _ _) (Subgroup.map_le_iff_le_comap.mpr hSL)

end TorsionFreeTower

end HigmanEmbedding
