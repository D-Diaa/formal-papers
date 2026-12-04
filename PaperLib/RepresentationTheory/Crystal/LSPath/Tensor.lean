module

public import PaperLib.RepresentationTheory.Crystal.LSPath.Crystal

import PaperLib.RepresentationTheory.Crystal.WordTensor
import TauCeti.RepresentationTheory.Crystal.Highest
import TauCeti.RepresentationTheory.LSPath.Concatenation
import TauCeti.RepresentationTheory.LSPath.Realization
import TauCeti.RepresentationTheory.LSPath.Tensor

/-!
# Tensor Products, Concatenation, and Littlewood–Richardson Theory of Lakshmibai–Seshadri Paths

Let `P : RootPairing ι ℤ M N` be a finite reduced integral root pairing with base `b` and dominant
shapes `λ, μ ∈ dominantChamber P b`. Without assuming `Module.Finite ℤ M` or root spanning, this
module establishes Littelmann's concatenation realization of the Kashiwara tensor product
`B(λ) ⊗ B(μ)` on `TauCeti.LSPath`, the Littlewood–Richardson highest-weight criterion via
`λ`-dominant paths, formal character multiplicativity and connected-component decomposition, and
the explicit rank-one `A₁` Clebsch–Gordan path decomposition:

1. **Normal crystal characters**: `formalCharacter` splits over connected components into
   Weyl-invariant summands in `AddMonoidAlgebra ℤ X`.
2. **Concatenation embedding and intertwining**: `PaperLib.LSPath.concatPLPath` embeds
   `LSPath P b lam × LSPath P b mu` injectively into `PLPath ℚ (ℚ ⊗[ℤ] M)`, realizes tensor
   weights and string lengths via endpoints and minimal coroot heights, and intertwines tensor
   crystal operators and words with `PLPath.raise`, `PLPath.lower`, `PLPath.raiseWord`, and
   `PLPath.lowerWord`.
3. **`λ`-dominant paths and Littlewood–Richardson generation**: `(π, η)` in `B(λ) ⊗ B(μ)` is
   highest-weight iff `π = straight λ` and `PaperLib.LSPath.IsWeightDominant hmu lam η`
   (`εᵢ(η) ≤ ⟨λ, αᵢ^∨⟩`, equivalently `(1 ⊗ λ) + η(t)` stays in the dominant chamber for all
   `t ∈ [0, 1]`); every `λ`-dominant path satisfies `λ + wt(η) ∈ dominantChamber P b`, and
   `B(λ) ⊗ B(μ)` is generated under lowering words from `(straight λ, η)` for `λ`-dominant `η`.
4. **Rank-one `A₁` Clebsch–Gordan decomposition**: on `typeASimplyConnectedRootDatum 1` at
   fundamental weight `ω₁`, `B(ω₁) = {straight ω₁, typeAOneLoweredOmega}`, giving the two
   highest-weight vertices `(straight ω₁, straight ω₁)` (weight `2 • ω₁`) and the isolated vertex
   `(straight ω₁, typeAOneLoweredOmega)` (weight `0`) of `B(ω₁) ⊗ B(ω₁)`.

## Main declarations

- `PaperLib.NormalCrystal.formalCharacter_eq_sum_components`,
  `PaperLib.NormalCrystal.isWeylInvariant_formalCharacter_component`.
- `PaperLib.LSPath.concatPLPath`, `PaperLib.LSPath.concatPLPath_injective`,
  `PaperLib.LSPath.endpoint_concatPLPath`, `PaperLib.LSPath.minHeight_concatPLPath`,
  `PaperLib.LSPath.finalSubMinHeight_concatPLPath`, `PaperLib.LSPath.map_concatPLPath_tensor_e`,
  `PaperLib.LSPath.map_concatPLPath_tensor_f`, `PaperLib.LSPath.map_concatPLPath_tensor_eWord`,
  `PaperLib.LSPath.map_concatPLPath_tensor_fWord`.
- `PaperLib.LSPath.IsWeightDominant`, `PaperLib.LSPath.isWeightDominant_iff_forall_evalTimed`,
  `PaperLib.LSPath.add_wt_mem_dominantChamber_of_isWeightDominant`,
  `PaperLib.LSPath.forall_tensor_e_eq_none_iff`,
  `PaperLib.LSPath.exists_weightDominant_fWord_eq_some`,
  `PaperLib.LSPath.surjective_connectedComponentMk_weightDominant`,
  `PaperLib.LSPath.formalCharacter_mul_formalCharacter`.
- `PaperLib.LSPath.typeAOneOmega`, `PaperLib.LSPath.typeAOneLoweredOmega`,
  `PaperLib.LSPath.eq_straight_or_typeAOneLoweredOmega`,
  `PaperLib.LSPath.forall_tensor_e_eq_none_typeAOneOmega_iff`,
  `PaperLib.LSPath.tensor_e_isolated_typeAOneOmega`,
  `PaperLib.LSPath.tensor_f_isolated_typeAOneOmega`,
  `PaperLib.LSPath.not_isWeightDominant_stretch_typeAOneLoweredOmega`.

## References

- P. Littelmann, *A Littlewood-Richardson rule for symmetrizable Kac-Moody algebras*,
  Invent. Math. **116** (1994), 329–346, DOI `10.1007/bf01231564`.
- P. Littelmann, *Paths and root operators in representation theory*,
  Ann. of Math. (2) **142** (1995), no. 3, 499–525, DOI `10.2307/2118553`.
- J. Hong and S.-J. Kang, *Introduction to Quantum Groups and Crystal Bases*,
  Graduate Studies in Mathematics **42**, Amer. Math. Soc., 2002, DOI `10.1090/gsm/042`.
- D. Bump and A. Schilling, *Crystal Bases: Representations and Combinatorics*,
  World Scientific, 2017, DOI `10.1142/9876`.
-/

public section

open TensorProduct RootPairing TauCeti

/-! ### 1. Formal character component decomposition for normal crystals -/

namespace PaperLib.NormalCrystal

open TauCeti TauCeti.NormalCrystal

section Character

variable {ι X Y B : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} {b : P.Base}

/-- **Connected-component decomposition of the formal character**: the formal character of a finite
normal crystal `c` equals the sum of the formal characters of its crystal-graph connected
components. -/
theorem formalCharacter_eq_sum_components [Fintype B] (c : NormalCrystal P b B)
    [Fintype c.graph.ConnectedComponent] [∀ C : c.graph.ConnectedComponent, Fintype C] :
    c.formalCharacter = ∑ C : c.graph.ConnectedComponent, (c.component C).formalCharacter := by
  rw [c.sigmaComponentsIso.formalCharacter_eq, formalCharacter_sigma]

/-- **Weyl invariance of connected-component characters**: over a finite reduced root datum, the
formal character of every finite connected component of a normal crystal is invariant under
`P.weylGroup`. -/
theorem isWeylInvariant_formalCharacter_component [Finite ι] [P.IsReduced]
    (c : NormalCrystal P b B) (C : c.graph.ConnectedComponent) [Fintype C] :
    IsWeylInvariant P (c.component C).formalCharacter :=
  (c.component C).isWeylInvariant_formalCharacter

end Character

end PaperLib.NormalCrystal

namespace PaperLib.LSPath

open TauCeti TauCeti.LSPath PaperLib.NormalCrystal

/-! ### 2. Concatenation embedding and root-operator intertwining on `B(λ) ⊗ B(μ)` -/

section ConcatInjectiveHelpers

variable {𝕜 V : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V]

private theorem isReduced_append_cons_of_sameRay {init tail : List V} {a v : V}
    (hinit : PLPath.IsReduced 𝕜 (init ++ [a])) (htail : PLPath.IsReduced 𝕜 tail)
    (hv : v ≠ 0) (hav : SameRay 𝕜 a v) (hhead : ∀ w ∈ tail.head?, ¬ SameRay 𝕜 v w) :
    PLPath.IsReduced 𝕜 (init ++ v :: tail) := by
  induction init with
  | nil => exact PLPath.isReduced_cons_iff.mpr ⟨hv, hhead, htail⟩
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hinit ⊢
      obtain ⟨hx, hxa, ha_red⟩ := PLPath.isReduced_cons_iff.mp hinit
      refine PLPath.isReduced_cons_iff.mpr ⟨hx, ?_, ih ha_red⟩
      intro w hw hxw
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
      subst hw
      exact hxa a (by simp) (hxw.trans_of_ne_zero hav.symm hv)
    | cons y ys =>
      simp only [List.cons_append] at hinit ⊢
      obtain ⟨hx, hxy, hrest⟩ := PLPath.isReduced_cons_iff.mp hinit
      exact PLPath.isReduced_cons_iff.mpr ⟨hx, by simpa using hxy, ih hrest⟩

private theorem exists_normalize_append_eq {init r : List V} {a : V}
    (hinit : PLPath.IsReduced 𝕜 (init ++ [a])) (hr : PLPath.IsReduced 𝕜 r) :
    ∃ (b : V) (tail : List V),
      PLPath.normalize 𝕜 ((init ++ [a]) ++ r) = init ++ (a + b) :: tail ∧
        SameRay 𝕜 a b ∧ ((b = 0 ∧ r = tail) ∨ (b ≠ 0 ∧ r = b :: tail)) := by
  have ha : a ≠ 0 := hinit.ne_zero a (by simp)
  cases r with
  | nil =>
    refine ⟨0, [], ?_, SameRay.zero_right a, Or.inl ⟨rfl, rfl⟩⟩
    simp only [List.append_nil, add_zero]
    exact hinit.normalize_eq
  | cons b' tail' =>
    obtain ⟨hb', hbt, htail'⟩ := PLPath.isReduced_cons_iff.mp hr
    by_cases hray : SameRay 𝕜 a b'
    · refine ⟨b', tail', ?_, hray, Or.inr ⟨hb', rfl⟩⟩
      have hred : PLPath.IsReduced 𝕜 (init ++ (a + b') :: tail') :=
        isReduced_append_cons_of_sameRay hinit htail' (hray.add_ne_zero ha)
          (SameRay.rfl.add_right hray) fun w hw ↦
            mt (hray.sameRay_add_left_iff hb').mp (hbt w hw)
      have hmove : PLPath.Move 𝕜 (init ++ a :: b' :: tail') (init ++ (a + b') :: tail') :=
        .merge init tail' hray
      simpa only [List.append_assoc, List.singleton_append] using
        hmove.normalize_eq.trans hred.normalize_eq
    · refine ⟨0, b' :: tail', ?_, SameRay.zero_right a, Or.inl ⟨rfl, rfl⟩⟩
      have hred : PLPath.IsReduced 𝕜 (init ++ a :: b' :: tail') :=
        isReduced_append_cons_of_sameRay hinit hr ha SameRay.rfl (by simpa using hray)
      simpa only [List.append_assoc, List.singleton_append, add_zero] using hred.normalize_eq

private theorem not_lt_length_of_normalize_append_eq {S : Set V}
    (hS : S.Pairwise fun u v ↦ ¬ SameRay 𝕜 u v) (h0 : (0 : V) ∉ S)
    {q₁ q₂ : List (𝕜 × V)} {d₁ d₂ : 𝕜} {a₁ a₂ b₁ b₂ : V} {tail₁ tail₂ : List V}
    (hp₁ : PLPath.IsDistinguished S (q₁ ++ [(d₁, a₁)]))
    (hp₂ : PLPath.IsDistinguished S (q₂ ++ [(d₂, a₂)]))
    (hray₁ : SameRay 𝕜 a₁ b₁)
    (heq : q₁.map Prod.snd ++ (a₁ + b₁) :: tail₁ = q₂.map Prod.snd ++ (a₂ + b₂) :: tail₂) :
    ¬ q₁.length < q₂.length := by
  intro hlt
  have hmem₁ (x) (hx : x ∈ q₁ ++ [(d₁, a₁)]) : 0 < x.1 ∧ x.1⁻¹ • x.2 ∈ S :=
    ⟨PLPath.isTimed_iff.mp hp₁.isTimed x hx, hp₁.slope_mem x hx⟩
  have hmem₂ (x) (hx : x ∈ q₂ ++ [(d₂, a₂)]) : 0 < x.1 ∧ x.1⁻¹ • x.2 ∈ S :=
    ⟨PLPath.isTimed_iff.mp hp₂.isTimed x hx, hp₂.slope_mem x hx⟩
  rcases hq₂_elem : q₂[q₁.length] with ⟨d₂', u₂'⟩
  have hsplit : q₂ = q₂.take q₁.length ++ (d₂', u₂') :: q₂.drop (q₁.length + 1) := by
    rw [← hq₂_elem, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hmap₂ : q₂.map Prod.snd =
      (q₂.take q₁.length).map Prod.snd ++ u₂' :: (q₂.drop (q₁.length + 1)).map Prod.snd := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  rw [hmap₂, List.append_assoc, List.cons_append] at heq
  have hlen : (q₁.map Prod.snd).length = ((q₂.take q₁.length).map Prod.snd).length := by
    simp [Nat.min_eq_left hlt.le]
  obtain ⟨hinit, hcons⟩ := List.append_inj heq hlen
  have hq_eq : q₁ = q₂.take q₁.length :=
    hS.eq_of_map_snd_eq_of_inv_smul_mem h0
      (fun x hx ↦ hmem₁ x (List.mem_append_left _ hx))
      (fun x hx ↦ hmem₂ x (List.mem_append_left _ (List.mem_of_mem_take hx))) hinit
  have hab : a₁ + b₁ = u₂' := (List.cons.inj hcons).1
  have hdur₁ := hp₁.duration_eq_one; have hdur₂ := hp₂.duration_eq_one
  conv_lhs at hdur₂ => rw [hsplit]
  rw [← hq_eq] at hdur₂
  simp only [PLPath.duration_append, PLPath.duration_cons, PLPath.duration_nil,
    add_zero] at hdur₁ hdur₂
  have hu_mem_q₂ : (d₂', u₂') ∈ q₂ := hq₂_elem ▸ List.getElem_mem hlt
  have hd₁ : 0 < d₁ := (hmem₁ (d₁, a₁) (by simp)).1
  have hd₂ : 0 < d₂ := (hmem₂ (d₂, a₂) (by simp)).1
  have hd₂' : 0 < d₂' := (hmem₂ (d₂', u₂') (List.mem_append_left _ hu_mem_q₂)).1
  have hrest_nn : 0 ≤ PLPath.duration (q₂.drop (q₁.length + 1)) :=
    PLPath.duration_nonneg fun x hx ↦
      (hmem₂ x (List.mem_append_left _ (List.mem_of_mem_drop hx))).1.le
  have hd_gt : d₂' < d₁ := by linarith
  have hs₁_mem : d₁⁻¹ • a₁ ∈ S := (hmem₁ (d₁, a₁) (by simp)).2
  have hs₂_mem : d₂'⁻¹ • u₂' ∈ S := (hmem₂ (d₂', u₂') (List.mem_append_left _ hu_mem_q₂)).2
  have hray_au : SameRay 𝕜 a₁ u₂' := hab ▸ SameRay.rfl.add_right hray₁
  have hs_eq : d₁⁻¹ • a₁ = d₂'⁻¹ • u₂' := by
    by_contra hne
    exact hS hs₁_mem hs₂_mem hne
      ((hray_au.pos_smul_left (inv_pos.mpr hd₁)).pos_smul_right (inv_pos.mpr hd₂'))
  set s := d₁⁻¹ • a₁
  have ha₁_eq : a₁ = d₁ • s := by rw [smul_inv_smul₀ hd₁.ne']
  have hu₂_eq : u₂' = d₂' • s := by rw [hs_eq, smul_inv_smul₀ hd₂'.ne']
  have hb₁_eq : b₁ = -((d₁ - d₂') • s) := by
    calc b₁ = u₂' - a₁ := eq_sub_of_add_eq' hab
      _ = d₂' • s - d₁ • s := by rw [hu₂_eq, ha₁_eq]
      _ = -((d₁ - d₂') • s) := by rw [sub_smul, neg_sub]
  have hδ : 0 < d₁ - d₂' := sub_pos.mpr hd_gt
  have hray_neg : SameRay 𝕜 s (-s) := by
    have h1 : SameRay 𝕜 (d₁ • s) (-((d₁ - d₂') • s)) := ha₁_eq ▸ hb₁_eq ▸ hray₁
    have h2 := (h1.pos_smul_left (inv_pos.mpr hd₁)).pos_smul_right (inv_pos.mpr hδ)
    rwa [inv_smul_smul₀ hd₁.ne', smul_neg, inv_smul_smul₀ hδ.ne'] at h2
  exact h0 (eq_zero_of_sameRay_self_neg hray_neg ▸ hs₁_mem)

private theorem eq_and_eq_of_isDistinguished_of_isReduced {S : Set V}
    (hS : S.Pairwise fun u v ↦ ¬ SameRay 𝕜 u v) (h0 : (0 : V) ∉ S)
    {p₁ p₂ : List (𝕜 × V)} {r₁ r₂ : List V}
    (hp₁ : PLPath.IsDistinguished S p₁) (hp₂ : PLPath.IsDistinguished S p₂)
    (hr₁ : PLPath.IsReduced 𝕜 r₁) (hr₂ : PLPath.IsReduced 𝕜 r₂)
    (heq : PLPath.ofSegments 𝕜 (p₁.map Prod.snd ++ r₁) =
      PLPath.ofSegments 𝕜 (p₂.map Prod.snd ++ r₂)) :
    p₁ = p₂ ∧ r₁ = r₂ := by
  have hp₁_ne : p₁ ≠ [] := by rintro rfl; simpa using hp₁.duration_eq_one
  have hp₂_ne : p₂ ≠ [] := by rintro rfl; simpa using hp₂.duration_eq_one
  set q₁ := p₁.dropLast
  set q₂ := p₂.dropLast
  rcases hlast₁ : p₁.getLast hp₁_ne with ⟨d₁, a₁⟩
  rcases hlast₂ : p₂.getLast hp₂_ne with ⟨d₂, a₂⟩
  have hp₁_split : p₁ = q₁ ++ [(d₁, a₁)] := by rw [← hlast₁, List.dropLast_append_getLast hp₁_ne]
  have hp₂_split : p₂ = q₂ ++ [(d₂, a₂)] := by rw [← hlast₂, List.dropLast_append_getLast hp₂_ne]
  rw [hp₁_split] at hp₁ heq ⊢
  rw [hp₂_split] at hp₂ heq ⊢
  have hred₁ : PLPath.IsReduced 𝕜 (q₁.map Prod.snd ++ [a₁]) := by simpa using hp₁.isReduced hS h0
  have hred₂ : PLPath.IsReduced 𝕜 (q₂.map Prod.snd ++ [a₂]) := by simpa using hp₂.isReduced hS h0
  obtain ⟨b₁, tail₁, hnorm₁, hray₁, hr₁_eq⟩ := exists_normalize_append_eq hred₁ hr₁
  obtain ⟨b₂, tail₂, hnorm₂, hray₂, hr₂_eq⟩ := exists_normalize_append_eq hred₂ hr₂
  have hnorm_eq : q₁.map Prod.snd ++ (a₁ + b₁) :: tail₁ =
      q₂.map Prod.snd ++ (a₂ + b₂) :: tail₂ := by
    have hseg := congrArg PLPath.segments heq
    simp only [PLPath.segments_ofSegments, List.map_append, List.map_singleton] at hseg
    exact hnorm₁.symm.trans (hseg.trans hnorm₂)
  have hlen_eq : q₁.length = q₂.length := le_antisymm
    (not_lt.mp (not_lt_length_of_normalize_append_eq hS h0 hp₂ hp₁ hray₂ hnorm_eq.symm))
    (not_lt.mp (not_lt_length_of_normalize_append_eq hS h0 hp₁ hp₂ hray₁ hnorm_eq))
  obtain ⟨hinit, hcons⟩ := List.append_inj hnorm_eq (by simp [hlen_eq])
  have hmem₁ (x) (hx : x ∈ q₁ ++ [(d₁, a₁)]) : 0 < x.1 ∧ x.1⁻¹ • x.2 ∈ S :=
    ⟨PLPath.isTimed_iff.mp hp₁.isTimed x hx, hp₁.slope_mem x hx⟩
  have hmem₂ (x) (hx : x ∈ q₂ ++ [(d₂, a₂)]) : 0 < x.1 ∧ x.1⁻¹ • x.2 ∈ S :=
    ⟨PLPath.isTimed_iff.mp hp₂.isTimed x hx, hp₂.slope_mem x hx⟩
  have hq_eq : q₁ = q₂ :=
    hS.eq_of_map_snd_eq_of_inv_smul_mem h0
      (fun x hx ↦ hmem₁ x (List.mem_append_left _ hx))
      (fun x hx ↦ hmem₂ x (List.mem_append_left _ hx)) hinit
  obtain ⟨hab, htail⟩ := List.cons.inj hcons
  have hd₁_eq : d₁ = d₂ := by
    have h1 := hp₁.duration_eq_one
    have h2 := hp₂.duration_eq_one
    rw [hq_eq] at h1
    simp only [PLPath.duration_append, PLPath.duration_cons, PLPath.duration_nil,
      add_zero] at h1 h2
    linarith
  have hd₁ : 0 < d₁ := (hmem₁ (d₁, a₁) (by simp)).1
  have ha₁_nz : a₁ ≠ 0 := hred₁.ne_zero a₁ (by simp)
  have hab_nz : a₁ + b₁ ≠ 0 := hray₁.add_ne_zero ha₁_nz
  have hray_aa : SameRay 𝕜 a₁ a₂ :=
    (SameRay.rfl.add_right hray₁).trans_of_ne_zero
      (hab ▸ (SameRay.rfl.add_right hray₂).symm) hab_nz
  have hs_eq : d₁⁻¹ • a₁ = d₂⁻¹ • a₂ := by
    rw [← hd₁_eq]
    by_contra hne
    exact hS (hmem₁ (d₁, a₁) (by simp)).2 (hd₁_eq ▸ (hmem₂ (d₂, a₂) (by simp)).2) hne
      ((hray_aa.pos_smul_left (inv_pos.mpr hd₁)).pos_smul_right (inv_pos.mpr hd₁))
  have ha_eq : a₁ = a₂ := by
    rw [← smul_inv_smul₀ hd₁.ne' a₁, hs_eq, ← hd₁_eq, smul_inv_smul₀ hd₁.ne' a₂]
  have hb_eq : b₁ = b₂ := add_left_cancel (ha_eq ▸ hab)
  refine ⟨by rw [hq_eq, hd₁_eq, ha_eq], ?_⟩
  rcases hr₁_eq with ⟨hb₁0, rfl⟩ | ⟨hb₁0, rfl⟩ <;>
    rcases hr₂_eq with ⟨hb₂0, rfl⟩ | ⟨hb₂0, rfl⟩
  · exact htail
  · exact absurd (hb₁0 ▸ hb_eq.symm) hb₂0
  · exact absurd (hb₂0 ▸ hb_eq) hb₁0
  · rw [hb_eq, htail]

end ConcatInjectiveHelpers

section Concatenation

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam mu : M}

/-- Littelmann's concatenation map `(π, η) ↦ toRatPLPath π * toRatPLPath η` sending a pair of
Lakshmibai–Seshadri paths of shapes `λ` and `μ` to their concatenated canonical rational path in
`PLPath ℚ (ℚ ⊗[ℤ] M)`. -/
noncomputable def concatPLPath (p : LSPath P b lam × LSPath P b mu) : PLPath ℚ (ℚ ⊗[ℤ] M) :=
  toRatPLPath p.1 * toRatPLPath p.2

/-- Unfolding equation for `PaperLib.LSPath.concatPLPath`. -/
theorem concatPLPath_def (p : LSPath P b lam × LSPath P b mu) :
    concatPLPath p = toRatPLPath p.1 * toRatPLPath p.2 := (rfl)

/-- Evaluation of `PaperLib.LSPath.concatPLPath` on a pair `(π, η)` concatenates their canonical
rational realizations. -/
@[simp, grind =]
theorem concatPLPath_apply (π : LSPath P b lam) (η : LSPath P b mu) :
    concatPLPath (π, η) = toRatPLPath π * toRatPLPath η := (rfl)

private theorem toRatPLPath_eq_one_of_zero (π : LSPath P b (0 : M)) : toRatPLPath π = 1 := by
  have hS := pairwise_not_sameRay_ratWeightMap_orbit P b (0 : M)
  have hmem0 : (0 : ℚ ⊗[ℤ] M) ∈
      Set.range (fun w : P.weylGroup ↦ ratWeightMap P (w • (0 : M))) :=
    ⟨1, by simp⟩
  have hdist : PLPath.HasDistinguished
      (Set.range fun w : P.weylGroup ↦ ratWeightMap P (w • (0 : M))) (toRatPLPath π) := by
    rw [toRatPLPath_def]
    exact π.hasDistinguished_toPLPath ℚ (ratWeightMap P)
  rw [hdist.eq_straight_zero hS hmem0, PLPath.straight_zero]

/-- **Injectivity of path concatenation on `B(λ) × B(μ)`**: for dominant shapes `λ` and `μ`,
concatenating canonical rational realizations embeds `LSPath P b lam × LSPath P b mu` injectively
into `PLPath ℚ (ℚ ⊗[ℤ] M)`, with no finite-rank or root-spanning assumption on `M`. -/
theorem concatPLPath_injective (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) :
    Function.Injective
      (concatPLPath : LSPath P b lam × LSPath P b mu → PLPath ℚ (ℚ ⊗[ℤ] M)) := by
  have := P.flip_isReduced
  rintro ⟨π₁, η₁⟩ ⟨π₂, η₂⟩ heq
  rw [concatPLPath_apply, concatPLPath_apply] at heq
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hπ₁ : toRatPLPath π₁ = 1 := toRatPLPath_eq_one_of_zero π₁
    have hπ₂ : toRatPLPath π₂ = 1 := toRatPLPath_eq_one_of_zero π₂
    rw [hπ₁, hπ₂, one_mul, one_mul] at heq
    exact Prod.ext (toRatPLPath_injective hlam (hπ₁.trans hπ₂.symm))
      (toRatPLPath_injective hmu heq)
  · set S := Set.range fun w : P.weylGroup ↦ ratWeightMap P (w • lam)
    have hS : S.Pairwise fun u v ↦ ¬ SameRay ℚ u v :=
      pairwise_not_sameRay_ratWeightMap_orbit P b lam
    have h0 : (0 : ℚ ⊗[ℤ] M) ∉ S := by
      rintro ⟨w, hw⟩
      have hw0 : w • lam = 0 := ratWeightMap_injective P (hw.trans (map_zero _).symm)
      exact hlam0 (by simpa using congrArg (w⁻¹ • ·) hw0)
    have hp₁ : PLPath.IsDistinguished S (π₁.timed ℚ (ratWeightMap P)) :=
      π₁.isDistinguished_timed ℚ (ratWeightMap P) hlam (ratWeightMap_injective P).injOn
    have hp₂ : PLPath.IsDistinguished S (π₂.timed ℚ (ratWeightMap P)) :=
      π₂.isDistinguished_timed ℚ (ratWeightMap P) hlam (ratWeightMap_injective P).injOn
    have hseg_eq : PLPath.ofSegments ℚ
          ((π₁.timed ℚ (ratWeightMap P)).map Prod.snd ++ (toRatPLPath η₁).segments) =
        PLPath.ofSegments ℚ
          ((π₂.timed ℚ (ratWeightMap P)).map Prod.snd ++ (toRatPLPath η₂).segments) := by
      rw [PLPath.ofSegments_append, PLPath.ofSegments_append,
        PLPath.ofSegments_segments, PLPath.ofSegments_segments,
        ← toPLPath_def, ← toPLPath_def, ← toRatPLPath_def, ← toRatPLPath_def]
      exact heq
    obtain ⟨htimed, hη_seg⟩ := eq_and_eq_of_isDistinguished_of_isReduced hS h0 hp₁ hp₂
      (toRatPLPath η₁).isReduced (toRatPLPath η₂).isReduced hseg_eq
    exact Prod.ext (timed_injective hlam (ratWeightMap_injective P).injOn htimed)
      (toRatPLPath_injective hmu (PLPath.ext hη_seg))

/-- Two pairs of Lakshmibai–Seshadri paths of dominant shapes `λ` and `μ` have equal concatenated
rational paths if and only if the pairs are equal. -/
@[simp]
theorem concatPLPath_inj (hlam : lam ∈ P.dominantChamber b) (hmu : mu ∈ P.dominantChamber b)
    {p q : LSPath P b lam × LSPath P b mu} :
    concatPLPath p = concatPLPath q ↔ p = q :=
  (concatPLPath_injective hlam hmu).eq_iff

/-- The endpoint of `concatPLPath p` is the rational image of the tensor crystal weight
`((normalCrystal hlam).tensor (normalCrystal hmu)).wt p`. -/
@[simp]
theorem endpoint_concatPLPath (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (p : LSPath P b lam × LSPath P b mu) :
    (concatPLPath p).endpoint =
      ratWeightMap P (((normalCrystal hlam).tensor (normalCrystal hmu)).wt p) := by
  rw [concatPLPath_def, PLPath.endpoint_mul, NormalCrystal.tensor_wt, map_add,
    normalCrystal_wt, normalCrystal_wt, ratWeightMap_wt, ratWeightMap_wt]

/-- The minimal `i`-coroot height of `concatPLPath p` equals minus the tensor raising string
length `εᵢ(p)`. -/
@[simp]
theorem minHeight_concatPLPath (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (i : b.support) (p : LSPath P b lam × LSPath P b mu) :
    (concatPLPath p).minHeight (ratCorootForm P i) =
      -(((normalCrystal hlam).tensor (normalCrystal hmu)).ε i p : ℚ) := by
  have hcast : (((normalCrystal hlam).tensor (normalCrystal hmu)).ε i p : ℚ) =
      ((((normalCrystal hlam).tensor (normalCrystal hmu)).ε i p : ℤ) : ℚ) := by norm_cast
  rw [concatPLPath_def, PLPath.minHeight_mul, hcast, NormalCrystal.tensor_ε_eq_max]
  push_cast
  rw [normalCrystal_ε, normalCrystal_ε, normalCrystal_wt,
    natCast_crystalEps, natCast_crystalEps, ← LinearMap.flip_apply, coroot'_wt]
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- The difference between the final and minimal `i`-coroot heights of `concatPLPath p` equals the
tensor lowering string length `φᵢ(p)`. -/
theorem finalSubMinHeight_concatPLPath (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (i : b.support) (p : LSPath P b lam × LSPath P b mu) :
    ratCorootForm P i (concatPLPath p).endpoint -
        (concatPLPath p).minHeight (ratCorootForm P i) =
      (((normalCrystal hlam).tensor (normalCrystal hmu)).φ i p : ℚ) := by
  have hdiff := ((normalCrystal hlam).tensor (normalCrystal hmu)).φ_sub_ε i p
  have hq : (((normalCrystal hlam).tensor (normalCrystal hmu)).φ i p : ℚ) -
      (((normalCrystal hlam).tensor (normalCrystal hmu)).ε i p : ℚ) =
      (P.coroot' i (((normalCrystal hlam).tensor (normalCrystal hmu)).wt p) : ℚ) := by
    exact_mod_cast hdiff
  rw [endpoint_concatPLPath hlam hmu, minHeight_concatPLPath hlam hmu,
    ratCorootForm_apply_ratWeightMap P]
  linarith [hq]

private theorem exists_intCast_gap_toRatPLPath (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) (η : LSPath P b mu) :
    ∃ n : ℤ,
      ratCorootForm P i (toRatPLPath π).endpoint -
        (toRatPLPath π).minHeight (ratCorootForm P i) +
        (toRatPLPath η).minHeight (ratCorootForm P i) = (n : ℚ) :=
  ⟨(crystalPhi hlam i π : ℤ) - (crystalEps hmu i η : ℤ), by
    push_cast; rw [natCast_crystalPhi, natCast_crystalEps]; ring⟩

/-- **Concatenation intertwines the tensor crystal raising operator `eᵢ` with `PLPath.raise`**,
including simultaneous definedness and vanishing. -/
@[simp]
theorem map_concatPLPath_tensor_e (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (i : b.support) (p : LSPath P b lam × LSPath P b mu) :
    (((normalCrystal hlam).tensor (normalCrystal hmu)).e i p).map concatPLPath =
      PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (concatPLPath p) := by
  obtain ⟨π, η⟩ := p
  have hcond : (crystalEps hmu i η ≤ crystalPhi hlam i π) ↔
      -(toRatPLPath η).minHeight (ratCorootForm P i) ≤
        ratCorootForm P i (toRatPLPath π).endpoint -
          (toRatPLPath π).minHeight (ratCorootForm P i) := by
    rw [← natCast_crystalEps hmu i η, ← natCast_crystalPhi hlam i π, Nat.cast_le]
  rw [NormalCrystal.tensor_e, concatPLPath_apply,
    PLPath.raise_mul (exists_intCast_gap_toRatPLPath hlam hmu i π η)]
  simp only [normalCrystal_ε, normalCrystal_φ, normalCrystal_e, hcond]
  split_ifs
  · rw [Option.map_map, ← map_toRatPLPath_crystalRaise hlam i π, Option.map_map]; rfl
  · rw [Option.map_map, ← map_toRatPLPath_crystalRaise hmu i η, Option.map_map]; rfl

/-- **Concatenation intertwines the tensor crystal lowering operator `fᵢ` with `PLPath.lower`**,
including simultaneous definedness and vanishing. -/
@[simp]
theorem map_concatPLPath_tensor_f (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (i : b.support) (p : LSPath P b lam × LSPath P b mu) :
    (((normalCrystal hlam).tensor (normalCrystal hmu)).f i p).map concatPLPath =
      PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (concatPLPath p) := by
  obtain ⟨π, η⟩ := p
  have hcond : (crystalEps hmu i η < crystalPhi hlam i π) ↔
      -(toRatPLPath η).minHeight (ratCorootForm P i) <
        ratCorootForm P i (toRatPLPath π).endpoint -
          (toRatPLPath π).minHeight (ratCorootForm P i) := by
    rw [← natCast_crystalEps hmu i η, ← natCast_crystalPhi hlam i π, Nat.cast_lt]
  rw [NormalCrystal.tensor_f, concatPLPath_apply,
    PLPath.lower_mul (exists_intCast_gap_toRatPLPath hlam hmu i π η)]
  simp only [normalCrystal_ε, normalCrystal_φ, normalCrystal_f, hcond]
  split_ifs
  · rw [Option.map_map, ← map_toRatPLPath_crystalLower hlam i π, Option.map_map]; rfl
  · rw [Option.map_map, ← map_toRatPLPath_crystalLower hmu i η, Option.map_map]; rfl

/-- Words of tensor crystal raising operators lift `PLPath.raiseWord` along `concatPLPath`. -/
@[simp]
theorem map_concatPLPath_tensor_eWord (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (w : List b.support) (p : LSPath P b lam × LSPath P b mu) :
    (((normalCrystal hlam).tensor (normalCrystal hmu)).eWord w p).map concatPLPath =
      PLPath.raiseWord (fun i : b.support ↦ ratCorootForm P i)
        (fun i : b.support ↦ ratWeightMap P (P.root i)) w (concatPLPath p) := by
  induction w generalizing p with
  | nil => simp
  | cons i w ih =>
    rw [NormalCrystal.eWord_cons, PLPath.raiseWord_cons, ← map_concatPLPath_tensor_e hlam hmu i p]
    cases ((normalCrystal hlam).tensor (normalCrystal hmu)).e i p with
    | none => rfl
    | some q => exact ih q

/-- Words of tensor crystal lowering operators lift `PLPath.lowerWord` along `concatPLPath`. -/
@[simp]
theorem map_concatPLPath_tensor_fWord (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (w : List b.support) (p : LSPath P b lam × LSPath P b mu) :
    (((normalCrystal hlam).tensor (normalCrystal hmu)).fWord w p).map concatPLPath =
      PLPath.lowerWord (fun i : b.support ↦ ratCorootForm P i)
        (fun i : b.support ↦ ratWeightMap P (P.root i)) w (concatPLPath p) := by
  induction w generalizing p with
  | nil => simp
  | cons i w ih =>
    rw [NormalCrystal.fWord_cons, PLPath.lowerWord_cons, ← map_concatPLPath_tensor_f hlam hmu i p]
    cases ((normalCrystal hlam).tensor (normalCrystal hmu)).f i p with
    | none => rfl
    | some q => exact ih q

end Concatenation

/-! ### 3. `λ`-dominant paths and Littlewood–Richardson highest-weight decomposition -/

section WeightDominant

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam mu : M}

/-- A Lakshmibai–Seshadri path `η ∈ B(μ)` of dominant shape `μ` is **`λ`-dominant** if
`εᵢ(η) ≤ ⟨λ, αᵢ^∨⟩` for every simple root `i ∈ b.support`. -/
def IsWeightDominant (hmu : mu ∈ P.dominantChamber b) (lam : M) (η : LSPath P b mu) : Prop :=
  ∀ i : b.support, (crystalEps hmu i η : ℤ) ≤ P.coroot' i lam

/-- Unfolding equation for `PaperLib.LSPath.IsWeightDominant`. -/
theorem isWeightDominant_def (hmu : mu ∈ P.dominantChamber b) (lam : M) (η : LSPath P b mu) :
    IsWeightDominant hmu lam η = ∀ i : b.support, (crystalEps hmu i η : ℤ) ≤ P.coroot' i lam :=
  (rfl)

/-- A Lakshmibai–Seshadri path `η` of dominant shape `μ` is `λ`-dominant if and only if
`εᵢ(η) ≤ ⟨λ, αᵢ^∨⟩` for every simple root `i ∈ b.support`. -/
@[grind =]
theorem isWeightDominant_iff (hmu : mu ∈ P.dominantChamber b) (lam : M) (η : LSPath P b mu) :
    IsWeightDominant hmu lam η ↔ ∀ i : b.support, (crystalEps hmu i η : ℤ) ≤ P.coroot' i lam :=
  Iff.rfl

/-- For every dominant weight `λ`, the straight path `straight μ` is `λ`-dominant. -/
theorem isWeightDominant_straight (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) :
    IsWeightDominant hmu lam (straight mu) := by
  rw [isWeightDominant_iff]
  intro i
  have hε : crystalEps hmu i (straight mu) = 0 := by
    rw [← normalCrystal_ε, NormalCrystal.ε_eq_zero_iff]
    exact (forall_normalCrystal_e_eq_none_iff hmu).mpr rfl i
  rw [hε, Nat.cast_zero]
  exact (mem_dominantChamber P b lam).mp hlam i i.2

/-- **Parametrized chamber criterion for `λ`-dominance**: `η ∈ B(μ)` is `λ`-dominant if and only if
the translated parametrized path `(1 ⊗ λ) + η(t)` has nonnegative pairing with every simple coroot
at every time `t ∈ [0, 1]`. -/
theorem isWeightDominant_iff_forall_evalTimed (hmu : mu ∈ P.dominantChamber b) (lam : M)
    (η : LSPath P b mu) :
    IsWeightDominant hmu lam η ↔
      ∀ t ∈ Set.Icc (0 : ℚ) 1, ∀ i : b.support,
        0 ≤ ratCorootForm P i
          (ratWeightMap P lam + PLPath.evalTimed (η.timed ℚ (ratWeightMap P)) t) := by
  have hstep (i : b.support) :
      ((crystalEps hmu i η : ℤ) ≤ P.coroot' i lam) ↔
        ∀ t ∈ Set.Icc (0 : ℚ) 1,
          0 ≤ ratCorootForm P i
            (ratWeightMap P lam + PLPath.evalTimed (η.timed ℚ (ratWeightMap P)) t) := by
    have hq : ((crystalEps hmu i η : ℤ) ≤ P.coroot' i lam) ↔
        ((crystalEps hmu i η : ℚ) ≤ (P.coroot' i lam : ℚ)) := by norm_cast
    rw [hq, natCast_crystalEps, neg_le, toRatPLPath_def, toPLPath_def,
      PLPath.le_minHeight_ofSegments_iff (η.isTimed_timed ℚ (ratWeightMap P)), duration_timed]
    refine forall₂_congr fun t _ ↦ ?_
    rw [map_add, ratCorootForm_apply_ratWeightMap P, neg_le_iff_add_nonneg, add_comm]
  simp only [isWeightDominant_iff, hstep]
  exact ⟨fun h t ht i ↦ h i t ht, fun h i t ht ↦ h t ht i⟩

/-- **Dominance of shifted endpoints**: if `η ∈ B(μ)` is `λ`-dominant, then `λ + wt(η)` lies in
`dominantChamber P b` (even without requiring `λ` itself to be dominant in advance). -/
theorem add_wt_mem_dominantChamber_of_isWeightDominant (hmu : mu ∈ P.dominantChamber b)
    {η : LSPath P b mu} (hη : IsWeightDominant hmu lam η) :
    lam + wt hmu η ∈ P.dominantChamber b := by
  rw [mem_dominantChamber]
  intro i hi
  have h1 := (isWeightDominant_iff_forall_evalTimed hmu lam η).mp hη 1 (by simp) ⟨i, hi⟩
  have hend : PLPath.evalTimed (η.timed ℚ (ratWeightMap P)) 1 = ratWeightMap P (wt hmu η) := by
    rw [← η.duration_timed ℚ (ratWeightMap P),
      PLPath.evalTimed_duration (η.isTimed_timed ℚ (ratWeightMap P)),
      ← toPLPath_def, ← toRatPLPath_def, ratWeightMap_wt]
  rw [hend, ← map_add, ratCorootForm_apply_ratWeightMap P] at h1
  exact_mod_cast h1

/-- **Littlewood–Richardson highest-weight criterion for `B(λ) ⊗ B(μ)`**: a pair `(π, η)` in the
tensor crystal `(normalCrystal hlam).tensor (normalCrystal hmu)` is annihilated by every raising
operator `eᵢ` if and only if `π = straight λ` and `η` is `λ`-dominant. -/
theorem forall_tensor_e_eq_none_iff (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (p : LSPath P b lam × LSPath P b mu) :
    (∀ i, ((normalCrystal hlam).tensor (normalCrystal hmu)).e i p = none) ↔
      p.1 = straight lam ∧ IsWeightDominant hmu lam p.2 := by
  have := P.flip_isReduced
  obtain ⟨π, η⟩ := p
  have h1 : ∀ i : b.support,
      (((normalCrystal hlam).tensor (normalCrystal hmu)).e i (π, η) = none) ↔
        PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i))
          (π.toPLPath ℚ (ratWeightMap P) * η.toPLPath ℚ (ratWeightMap P)) = none := by
    intro i
    rw [← Option.map_eq_none_iff (f := concatPLPath), map_concatPLPath_tensor_e,
      concatPLPath_apply, toRatPLPath_def, toRatPLPath_def]
  simp_rw [h1]
  rw [π.forall_raise_mul_eq_none_iff η hlam hmu (ratWeightMap P)
    (fun i ↦ ratCorootForm P i) (fun i ↦ ratCorootForm_apply_ratWeightMap P i)]
  refine and_congr Iff.rfl ?_
  rw [isWeightDominant_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← toRatPLPath_def, ← neg_le_neg_iff, neg_neg, ← natCast_crystalEps hmu i η]
  exact_mod_cast Iff.rfl

/-- **Generation of `B(λ) ⊗ B(μ)` from `λ`-dominant paths**: every element `p` of the tensor
crystal `(normalCrystal hlam).tensor (normalCrystal hmu)` is obtained by applying a lowering word
to `(straight lam, η)` for some `λ`-dominant path `η ∈ B(μ)`. -/
theorem exists_weightDominant_fWord_eq_some (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (p : LSPath P b lam × LSPath P b mu) :
    ∃ (η : LSPath P b mu) (w : List b.support),
      IsWeightDominant hmu lam η ∧
        ((normalCrystal hlam).tensor (normalCrystal hmu)).fWord w (straight lam, η) = some p := by
  have := P.flip_isReduced; have := LSPath.finite hlam; have := LSPath.finite hmu
  obtain ⟨y, w, hy, hw⟩ :=
    ((normalCrystal hlam).tensor (normalCrystal hmu)).exists_highest_fWord_eq_some p
  obtain ⟨hy1, hy2⟩ := (forall_tensor_e_eq_none_iff hlam hmu y).mp hy
  refine ⟨y.2, w, hy2, ?_⟩
  rwa [← hy1, Prod.mk.eta]

/-- **Raising termination in `B(λ) ⊗ B(μ)` to a `λ`-dominant highest-weight pair**: every element
`p` can be raised by a word of crystal raising operators to `(straight lam, η)` for some
`λ`-dominant `η ∈ B(μ)`. -/
theorem exists_eWord_eq_some_weightDominant (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) (p : LSPath P b lam × LSPath P b mu) :
    ∃ (η : LSPath P b mu) (w : List b.support),
      IsWeightDominant hmu lam η ∧
        ((normalCrystal hlam).tensor (normalCrystal hmu)).eWord w p = some (straight lam, η) := by
  obtain ⟨η, w, hη, hw⟩ := exists_weightDominant_fWord_eq_some hlam hmu p
  exact ⟨η, w.reverse, hη,
    ((normalCrystal hlam).tensor (normalCrystal hmu)).fWord_eq_some_iff.mp hw⟩

private theorem graph_reachable_of_fWord_eq_some
    {c : NormalCrystal P b (LSPath P b lam × LSPath P b mu)}
    {w : List b.support} {x y : LSPath P b lam × LSPath P b mu}
    (h : c.fWord w x = some y) : c.graph.Reachable x y := by
  induction w generalizing x with
  | nil => rw [NormalCrystal.fWord_nil, Option.some.injEq] at h; exact h ▸ .refl _
  | cons i w ih =>
    obtain ⟨z, hz, hw⟩ := Option.bind_eq_some_iff.mp (c.fWord_cons i w x ▸ h)
    exact (c.graph_adj_of_f_eq_some hz).reachable.trans (ih hw)

/-- **Surjectivity onto tensor connected components**: every connected component of the crystal
graph of `B(λ) ⊗ B(μ)` is the component of `(straight lam, η)` for some `λ`-dominant path
`η ∈ B(μ)`. -/
theorem surjective_connectedComponentMk_weightDominant (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) :
    Function.Surjective (fun η : {η : LSPath P b mu // IsWeightDominant hmu lam η} ↦
      ((normalCrystal hlam).tensor (normalCrystal hmu)).graph.connectedComponentMk
        (straight lam, η.1)) := by
  intro C
  obtain ⟨p, rfl⟩ := C.exists_rep
  obtain ⟨η, w, hη, hw⟩ := exists_weightDominant_fWord_eq_some hlam hmu p
  exact ⟨⟨η, hη⟩, SimpleGraph.ConnectedComponent.eq.mpr (graph_reachable_of_fWord_eq_some hw)⟩

/-- **Formal character product formula for Lakshmibai–Seshadri tensor crystals**: the formal
character of `(normalCrystal hlam).tensor (normalCrystal hmu)` equals
`formalCharacter hlam * formalCharacter hmu` in `AddMonoidAlgebra ℤ M`. -/
theorem formalCharacter_mul_formalCharacter (hlam : lam ∈ P.dominantChamber b)
    (hmu : mu ∈ P.dominantChamber b) [Fintype (LSPath P b lam)] [Fintype (LSPath P b mu)] :
    ((normalCrystal hlam).tensor (normalCrystal hmu)).formalCharacter =
      formalCharacter hlam * formalCharacter hmu := by
  rw [NormalCrystal.formalCharacter_tensor,
    formalCharacter_eq_normalCrystal_formalCharacter hlam,
    formalCharacter_eq_normalCrystal_formalCharacter hmu]

end WeightDominant

/-! ### 4. Rank-one `A₁` fundamental path crystal and Clebsch–Gordan decomposition -/

section RankOneClebschGordan

open TauCeti.DynkinType

private theorem val_typeAOneSimpleNode : ((typeAOneSimpleNode : Fin (1 * (1 + 1))) : ℕ) = 0 :=
  Nat.lt_one_iff.mp (mem_typeASimplyConnectedBase_support.mp typeAOneSimpleNode.2)

private theorem eq_typeAOneSimpleNode (i : (typeASimplyConnectedBase 1).support) :
    i = typeAOneSimpleNode :=
  Subtype.ext (Fin.ext (by
    have hlt := mem_typeASimplyConnectedBase_support.mp i.2
    have hval := val_typeAOneSimpleNode
    omega))

/-- The fundamental weight `ω₁ = Pi.single 0 1` on the character lattice `Fin 1 → ℤ` of `A₁`. -/
def typeAOneOmega : Fin 1 → ℤ := Pi.single 0 1

/-- Unfolding equation for `PaperLib.LSPath.typeAOneOmega`. -/
theorem typeAOneOmega_def : typeAOneOmega = Pi.single 0 1 := (rfl)

/-- Every coordinate of the rank-one fundamental weight `typeAOneOmega` equals `1`. -/
@[simp, grind =]
theorem typeAOneOmega_apply (k : Fin 1) : typeAOneOmega k = 1 := by
  rw [typeAOneOmega_def, Subsingleton.elim k 0, Pi.single_eq_same]

/-- On the simply connected `A₁` root datum, `⟨ω₁, α₁^∨⟩ = 1`. -/
theorem coroot'_typeAOneSimpleNode_omega :
    (typeASimplyConnectedRootDatum 1).coroot' typeAOneSimpleNode typeAOneOmega = 1 := by
  rw [LinearMap.flip_apply, toLinearMap_typeASimplyConnectedRootDatum, coe_typeAOneSimpleNode,
    coroot_typeASimpleIndex, dotProduct_single, typeAOneOmega_apply, one_mul]

/-- On the simply connected `A₁` root datum, the simple root `α₁` equals `2 • ω₁`. -/
theorem root_typeAOneSimpleNode :
    (typeASimplyConnectedRootDatum 1).root typeAOneSimpleNode = 2 • typeAOneOmega := by
  funext k
  rw [coe_typeAOneSimpleNode, root_typeASimpleIndex, Subsingleton.elim k 0, Pi.smul_apply,
    typeAOneOmega_apply]
  decide

/-- The fundamental weight `ω₁` lies in the dominant chamber of the simply connected `A₁` root
datum. -/
theorem typeAOneOmega_mem_dominantChamber :
    typeAOneOmega ∈
      (typeASimplyConnectedRootDatum 1).dominantChamber (typeASimplyConnectedBase 1) := by
  rw [mem_dominantChamber]
  intro k hk
  rw [show k = typeAOneSimpleNode from congrArg Subtype.val (eq_typeAOneSimpleNode ⟨k, hk⟩),
    coroot'_typeAOneSimpleNode_omega]
  decide

/-- The weight `2 • ω₁` lies in the dominant chamber of the simply connected `A₁` root datum. -/
theorem two_smul_typeAOneOmega_mem_dominantChamber :
    2 • typeAOneOmega ∈
      (typeASimplyConnectedRootDatum 1).dominantChamber (typeASimplyConnectedBase 1) := by
  rw [mem_dominantChamber]
  intro k hk
  rw [show k = typeAOneSimpleNode from congrArg Subtype.val (eq_typeAOneSimpleNode ⟨k, hk⟩),
    map_nsmul, coroot'_typeAOneSimpleNode_omega, nsmul_eq_mul]
  decide

/-- The straight path `straight ω₁` in `B(ω₁)` has lowering string length `φ₁ = 1`. -/
@[simp]
theorem crystalPhi_straight_typeAOneOmega :
    crystalPhi typeAOneOmega_mem_dominantChamber typeAOneSimpleNode
      (straight typeAOneOmega :
        LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          typeAOneOmega) = 1 := by
  have hq : ((crystalPhi typeAOneOmega_mem_dominantChamber typeAOneSimpleNode
      (straight typeAOneOmega :
        LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          typeAOneOmega) : ℕ) : ℚ) = 1 := by
    rw [natCast_crystalPhi, toRatPLPath_straight, PLPath.endpoint_straight,
      PLPath.minHeight_straight,
      ratCorootForm_apply_ratWeightMap (typeASimplyConnectedRootDatum 1),
      coroot'_typeAOneSimpleNode_omega]
    norm_num
  exact_mod_cast hq

/-- The lowering operator `f₁` is defined on `straight ω₁` in `B(ω₁)`. -/
theorem isSome_f_straight_typeAOneOmega :
    ((normalCrystal typeAOneOmega_mem_dominantChamber).f typeAOneSimpleNode
      (straight typeAOneOmega)).isSome := by
  rw [← NormalCrystal.fIter_one, NormalCrystal.isSome_fIter_iff, normalCrystal_φ,
    crystalPhi_straight_typeAOneOmega]

/-- The lowered fundamental Lakshmibai–Seshadri path `f₁(π_{ω₁}) ∈ B(ω₁)` of weight `-ω₁` on the
simply connected `A₁` root datum. -/
noncomputable def typeAOneLoweredOmega :
    LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1) typeAOneOmega :=
  ((normalCrystal typeAOneOmega_mem_dominantChamber).f typeAOneSimpleNode
    (straight typeAOneOmega)).get isSome_f_straight_typeAOneOmega

/-- Unfolding equation for `PaperLib.LSPath.typeAOneLoweredOmega`. -/
theorem typeAOneLoweredOmega_def :
    typeAOneLoweredOmega = ((normalCrystal typeAOneOmega_mem_dominantChamber).f
      typeAOneSimpleNode (straight typeAOneOmega)).get isSome_f_straight_typeAOneOmega := (rfl)

/-- Lowering `straight ω₁` along the unique simple root of `A₁` yields `typeAOneLoweredOmega`. -/
@[simp]
theorem normalCrystal_f_straight_typeAOneOmega :
    (normalCrystal typeAOneOmega_mem_dominantChamber).f typeAOneSimpleNode
      (straight typeAOneOmega) = some typeAOneLoweredOmega :=
  (Option.some_get isSome_f_straight_typeAOneOmega).symm

/-- Raising `typeAOneLoweredOmega` along the unique simple root of `A₁` recovers `straight ω₁`. -/
@[simp]
theorem normalCrystal_e_typeAOneLoweredOmega :
    (normalCrystal typeAOneOmega_mem_dominantChamber).e typeAOneSimpleNode
      typeAOneLoweredOmega = some (straight typeAOneOmega) :=
  (normalCrystal typeAOneOmega_mem_dominantChamber).f_eq_some_iff.mp
    normalCrystal_f_straight_typeAOneOmega

/-- The lowered fundamental path `f₁(π_{ω₁})` has lattice weight `-ω₁`. -/
@[simp]
theorem wt_typeAOneLoweredOmega :
    wt typeAOneOmega_mem_dominantChamber typeAOneLoweredOmega = -typeAOneOmega := by
  have hwt := (normalCrystal typeAOneOmega_mem_dominantChamber).wt_of_f_eq_some
    normalCrystal_f_straight_typeAOneOmega
  simp only [normalCrystal_wt, wt_straight] at hwt
  rw [hwt, root_typeAOneSimpleNode]
  funext k
  simp [two_smul]

/-- The lowered fundamental path `typeAOneLoweredOmega` has raising string length `ε₁ = 1`. -/
@[simp]
theorem crystalEps_typeAOneLoweredOmega :
    crystalEps typeAOneOmega_mem_dominantChamber typeAOneSimpleNode typeAOneLoweredOmega = 1 := by
  have hε := (normalCrystal typeAOneOmega_mem_dominantChamber).ε_of_f_eq_some
    normalCrystal_f_straight_typeAOneOmega
  have h0 : (normalCrystal typeAOneOmega_mem_dominantChamber).ε typeAOneSimpleNode
      (straight typeAOneOmega) = 0 :=
    (NormalCrystal.ε_eq_zero_iff _).mpr
      ((forall_normalCrystal_e_eq_none_iff typeAOneOmega_mem_dominantChamber).mpr rfl
        typeAOneSimpleNode)
  simp only [normalCrystal_ε] at hε h0
  omega

/-- The lowered fundamental path `typeAOneLoweredOmega` has lowering string length `φ₁ = 0`. -/
@[simp]
theorem crystalPhi_typeAOneLoweredOmega :
    crystalPhi typeAOneOmega_mem_dominantChamber typeAOneSimpleNode typeAOneLoweredOmega = 0 := by
  have hφ := (normalCrystal typeAOneOmega_mem_dominantChamber).φ_of_f_eq_some
    normalCrystal_f_straight_typeAOneOmega
  simp only [normalCrystal_φ, crystalPhi_straight_typeAOneOmega] at hφ
  omega

/-- The lowering operator `f₁` annihilates `typeAOneLoweredOmega` in `B(ω₁)`. -/
@[simp]
theorem normalCrystal_f_typeAOneLoweredOmega :
    (normalCrystal typeAOneOmega_mem_dominantChamber).f typeAOneSimpleNode
      typeAOneLoweredOmega = none := by
  rw [← (normalCrystal typeAOneOmega_mem_dominantChamber).φ_eq_zero_iff, normalCrystal_φ]
  exact crystalPhi_typeAOneLoweredOmega

/-- The two fundamental Lakshmibai–Seshadri paths `straight ω₁` and `typeAOneLoweredOmega` are
distinct. -/
theorem straight_ne_typeAOneLoweredOmega :
    (straight typeAOneOmega :
      LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1) typeAOneOmega) ≠
      typeAOneLoweredOmega := by
  intro h
  have h0 := congrFun (congrArg (wt typeAOneOmega_mem_dominantChamber) h) 0
  rw [wt_straight, wt_typeAOneLoweredOmega, Pi.neg_apply, typeAOneOmega_apply] at h0
  omega

/-- **Exhaustion of `B(ω₁)` in type `A₁`**: every Lakshmibai–Seshadri path of fundamental shape
`ω₁` equals either `straight ω₁` or `typeAOneLoweredOmega = f₁(straight ω₁)`. -/
theorem eq_straight_or_typeAOneLoweredOmega
    (π : LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1) typeAOneOmega) :
    π = straight typeAOneOmega ∨ π = typeAOneLoweredOmega := by
  obtain ⟨w, hw⟩ := exists_fWord_straight_eq_some typeAOneOmega_mem_dominantChamber π
  cases w with
  | nil =>
    rw [NormalCrystal.fWord_nil, Option.some.injEq] at hw
    exact Or.inl hw.symm
  | cons i w' =>
    rw [eq_typeAOneSimpleNode i, NormalCrystal.fWord_cons, normalCrystal_f_straight_typeAOneOmega,
      Option.bind_some] at hw
    cases w' with
    | nil =>
      rw [NormalCrystal.fWord_nil, Option.some.injEq] at hw
      exact Or.inr hw.symm
    | cons j w'' =>
      rw [eq_typeAOneSimpleNode j, NormalCrystal.fWord_cons, normalCrystal_f_typeAOneLoweredOmega,
        Option.bind_none] at hw
      cases hw

/-- Positive witness: `straight ω₁ ∈ B(ω₁)` is `ω₁`-dominant. -/
theorem isWeightDominant_straight_typeAOneOmega :
    IsWeightDominant typeAOneOmega_mem_dominantChamber typeAOneOmega (straight typeAOneOmega) :=
  isWeightDominant_straight typeAOneOmega_mem_dominantChamber typeAOneOmega_mem_dominantChamber

/-- Non-trivial boundary witness: `typeAOneLoweredOmega = f₁(straight ω₁) ∈ B(ω₁)` is also
`ω₁`-dominant (`ε₁ = 1 ≤ ⟨ω₁, α₁^∨⟩ = 1`). -/
theorem isWeightDominant_typeAOneLoweredOmega :
    IsWeightDominant typeAOneOmega_mem_dominantChamber typeAOneOmega typeAOneLoweredOmega := by
  rw [isWeightDominant_iff]
  intro i
  rw [eq_typeAOneSimpleNode i, crystalEps_typeAOneLoweredOmega, coroot'_typeAOneSimpleNode_omega]
  decide

/-- Negative non-vacuity witness for `IsWeightDominant`: on `A₁`, the stretched path
`typeAOneLoweredOmega.stretch 2` in `B(2 • ω₁)` has `ε₁ = 2 > 1 = ⟨ω₁, α₁^∨⟩`, hence is **not**
`ω₁`-dominant. -/
theorem not_isWeightDominant_stretch_typeAOneLoweredOmega :
    ¬ IsWeightDominant two_smul_typeAOneOmega_mem_dominantChamber typeAOneOmega
      (typeAOneLoweredOmega.stretch 2 Nat.two_pos) := by
  rw [isWeightDominant_iff]
  intro h
  have h0 := h typeAOneSimpleNode
  rw [crystalEps_stretch typeAOneOmega_mem_dominantChamber Nat.two_pos
      two_smul_typeAOneOmega_mem_dominantChamber,
    crystalEps_typeAOneLoweredOmega, coroot'_typeAOneSimpleNode_omega] at h0
  omega

/-- **Explicit highest-weight vertices of `B(ω₁) ⊗ B(ω₁)` in type `A₁`**: a pair `p` is
highest-weight if and only if `p = (straight ω₁, straight ω₁)` or
`p = (straight ω₁, typeAOneLoweredOmega)`. -/
theorem forall_tensor_e_eq_none_typeAOneOmega_iff
    (p : LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1) typeAOneOmega ×
      LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1) typeAOneOmega) :
    (∀ i, ((normalCrystal typeAOneOmega_mem_dominantChamber).tensor
        (normalCrystal typeAOneOmega_mem_dominantChamber)).e i p = none) ↔
      p = (straight typeAOneOmega, straight typeAOneOmega) ∨
        p = (straight typeAOneOmega, typeAOneLoweredOmega) := by
  rw [forall_tensor_e_eq_none_iff]
  obtain ⟨π, η⟩ := p
  constructor
  · rintro ⟨rfl, -⟩
    exact (eq_straight_or_typeAOneLoweredOmega η).imp (congrArg _) (congrArg _)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, isWeightDominant_straight_typeAOneOmega⟩
    · exact ⟨rfl, isWeightDominant_typeAOneLoweredOmega⟩

/-- The top highest-weight vertex `(straight ω₁, straight ω₁)` of `B(ω₁) ⊗ B(ω₁)` has weight
`2 • ω₁`. -/
theorem wt_tensor_highest_top_typeAOneOmega :
    ((normalCrystal typeAOneOmega_mem_dominantChamber).tensor
      (normalCrystal typeAOneOmega_mem_dominantChamber)).wt
        (straight typeAOneOmega, straight typeAOneOmega) = 2 • typeAOneOmega := by
  rw [NormalCrystal.tensor_wt, normalCrystal_wt, wt_straight, two_smul]

/-- The second highest-weight vertex `(straight ω₁, typeAOneLoweredOmega)` of `B(ω₁) ⊗ B(ω₁)` has
weight `0`. -/
theorem wt_tensor_isolated_typeAOneOmega :
    ((normalCrystal typeAOneOmega_mem_dominantChamber).tensor
      (normalCrystal typeAOneOmega_mem_dominantChamber)).wt
        (straight typeAOneOmega, typeAOneLoweredOmega) = 0 := by
  rw [NormalCrystal.tensor_wt, normalCrystal_wt, wt_straight, wt_typeAOneLoweredOmega,
    add_neg_cancel]

/-- `(straight ω₁, typeAOneLoweredOmega)` is annihilated by every raising operator in
`B(ω₁) ⊗ B(ω₁)`. -/
@[simp]
theorem tensor_e_isolated_typeAOneOmega (i : (typeASimplyConnectedBase 1).support) :
    ((normalCrystal typeAOneOmega_mem_dominantChamber).tensor
      (normalCrystal typeAOneOmega_mem_dominantChamber)).e i
        (straight typeAOneOmega, typeAOneLoweredOmega) = none :=
  (forall_tensor_e_eq_none_typeAOneOmega_iff _).mpr (Or.inr rfl) i

/-- `(straight ω₁, typeAOneLoweredOmega)` is annihilated by every lowering operator in
`B(ω₁) ⊗ B(ω₁)`, hence forms an isolated singleton component `B(0)`. -/
@[simp]
theorem tensor_f_isolated_typeAOneOmega (i : (typeASimplyConnectedBase 1).support) :
    ((normalCrystal typeAOneOmega_mem_dominantChamber).tensor
      (normalCrystal typeAOneOmega_mem_dominantChamber)).f i
        (straight typeAOneOmega, typeAOneLoweredOmega) = none := by
  rw [eq_typeAOneSimpleNode i, NormalCrystal.tensor_f_of_le]
  · rw [normalCrystal_f_typeAOneLoweredOmega, Option.map_none]
  · rw [normalCrystal_φ, normalCrystal_ε, crystalPhi_straight_typeAOneOmega,
      crystalEps_typeAOneLoweredOmega]

end RankOneClebschGordan

end PaperLib.LSPath

end
