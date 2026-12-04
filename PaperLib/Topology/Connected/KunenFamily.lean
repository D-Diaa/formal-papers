module

public import PaperLib.Order.Filter.WeakPPoint

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Kunen's $2^{\mathfrak{c}}$ Family of Pairwise Rudin–Keisler Inequivalent Weak $P$-Points

This module establishes Kunen's theorem (1980) under standard Lean axioms, constructing an
injective $2^{\mathfrak{c}}$-indexed family of $\mathfrak{c}$-OK ultrafilters
(`Ultrafilter.IsContinuumOK`) and weak $P$-points (`Ultrafilter.IsWeakPPoint`) on $\mathbb{N}$,
and extracting a subfamily of cardinality $2^{2^{\aleph_0}}$ whose members are pairwise
Rudin–Keisler inequivalent (`Ultrafilter.RudinKeislerEquiv`).

## Main results

- `PaperLib.Ultrafilter.isContinuumOK_iff_forall_antitone`: characterization of
  `Ultrafilter.IsContinuumOK` via antitone sequences `D : ℕ → Set α` and
  $\mathcal{P}(\mathbb{N})$-indexed families `B : Set ℕ → Set α`.
- `PaperLib.Ultrafilter.exists_isContinuumOK_family`: existence under standard Lean axioms of an
  injective map `(Set ℕ → Bool) → Ultrafilter ℕ` whose values are $\mathfrak{c}$-OK ultrafilters.
- `PaperLib.Ultrafilter.exists_isWeakPPoint_family`: existence under standard Lean axioms of an
  injective map `(Set ℕ → Bool) → Ultrafilter ℕ` whose values are weak $P$-points on $\mathbb{N}$.
- `PaperLib.Ultrafilter.exists_pairwise_not_rudinKeislerEquiv_isWeakPPoint`: existence under
  standard Lean axioms of a type `I` of cardinality $2^{2^{\aleph_0}}$ and a family
  `u : I → Ultrafilter ℕ` of weak $P$-points that are pairwise Rudin–Keisler inequivalent.

## References

* K. Kunen, *Weak $P$-points in $\mathbf{N}^*$*, in *Topology, Vol. II* (Proc. Fourth Colloq.,
  Budapest, 1978), Colloq. Math. Soc. János Bolyai 23, North-Holland, Amsterdam–New York, 1980,
  pp. 741–749.
* [R. Engelking, *General Topology*][engelking_1989_general_topology] (1989), 2nd ed., Sigma
  Series in Pure Mathematics 6, Heldermann Verlag, Berlin, Ch. 3, §3.6, ISBN 3-88538-006-4,
  MR1039321.

## Tags

ultrafilter, weak P-point, continuum-OK, Rudin-Keisler equivalence, Stone-Cech remainder
-/

public section

namespace PaperLib.Ultrafilter

open Cardinal Filter Function Ordinal Set
open _root_.Ultrafilter (IsContinuumOK IsFree IsWeakPPoint RudinKeislerEquiv isContinuumOK_iff
  isFree_iff isKappaOK_iff_card_sub_one isKappaOK_iff_of_card_eq
  rudinKeislerEquiv_nat_iff_exists_equiv rudinKeislerEquiv_refl)

section AntitoneBridge

/-- Antitone-sequence characterization of `Ultrafilter.IsContinuumOK`: an ultrafilter $u$ on
$\alpha$ is $\mathfrak{c}$-OK if and only if $u$ is free (`Ultrafilter.IsFree`) and every
antitone sequence
$D : \mathbb{N} \to \mathcal{P}(\alpha)$ of members of $u$ admits a family
$B : \mathcal{P}(\mathbb{N}) \to \mathcal{P}(\alpha)$ in $u$ such that
$\bigl(\bigcap_{X \in S} B(X)\bigr) \setminus D(k)$ is finite whenever $|S| = k + 1$. -/
theorem isContinuumOK_iff_forall_antitone {α : Type*} {u : Ultrafilter α} :
    u.IsContinuumOK ↔
      u.IsFree ∧
        ∀ D : ℕ → Set α, Antitone D → (∀ k : ℕ, D k ∈ u) →
          ∃ B : Set ℕ → Set α, (∀ X : Set ℕ, B X ∈ u) ∧
            ∀ (k : ℕ) (S : Finset (Set ℕ)), S.card = k + 1 →
              ((⋂ X ∈ S, B X) \ D k).Finite := by
  have hcard : #(Set ℕ) = (𝔠 : Cardinal.{0}) := by simp
  refine ⟨fun hu ↦ ?_, fun ⟨hfree, hD_ok⟩ ↦ ?_⟩
  · obtain ⟨hfree, hOK⟩ := (isKappaOK_iff_of_card_eq hcard).mp (isContinuumOK_iff.mp hu)
    refine ⟨hfree, fun D _ hDu ↦ ?_⟩
    obtain ⟨B, hBu, hB⟩ := hOK D hDu
    exact ⟨B, hBu, fun k S hS ↦ hB S k (by omega)⟩
  · rw [isContinuumOK_iff, isKappaOK_iff_card_sub_one]
    refine ⟨hfree, fun A hAu ↦ ?_⟩
    let D : ℕ → Set α := fun k ↦ ⋂ j ≤ k, A j
    have hD_anti : Antitone D := fun k₁ k₂ hk x hx ↦
      mem_iInter₂.mpr fun j hj ↦ mem_iInter₂.mp hx j (hj.trans hk)
    have hDu : ∀ k : ℕ, D k ∈ u := fun k ↦
      (Filter.biInter_mem (finite_le_nat k)).mpr fun j _ ↦ hAu j
    obtain ⟨B, hBu, hB⟩ := hD_ok D hD_anti hDu
    have hcard_ord : #(𝔠 : Cardinal.{0}).ord.ToType = #(Set ℕ) :=
      (Cardinal.mk_ord_toType _).trans hcard.symm
    obtain ⟨e⟩ := Cardinal.eq.mp hcard_ord
    refine ⟨fun i ↦ B (e i), fun i ↦ hBu (e i), fun F hFne ↦ ?_⟩
    let S : Finset (Set ℕ) := F.map e.toEmbedding
    have hScard : S.card = (F.card - 1) + 1 := by
      rw [Finset.card_map]
      have hpos := Finset.card_pos.mpr hFne
      omega
    have hInter : (⋂ X ∈ S, B X) = ⋂ i ∈ F, B (e i) := by
      ext x
      simp only [S, mem_iInter, Finset.mem_map_equiv]
      exact ⟨fun hx i hi ↦ hx (e i) (by simpa using hi),
        fun hx X hX ↦ by simpa using hx (e.symm X) hX⟩
    refine (hInter ▸ hB (F.card - 1) S hScard).subset fun x ⟨hxB, hxnotA⟩ ↦
      ⟨hxB, fun hxD ↦ hxnotA (mem_iInter₂.mp hxD (F.card - 1) le_rfl)⟩

end AntitoneBridge

section KunenCodeMatrix

private abbrev KunenLevelPayload (m : ℕ) : Type :=
  Finset (Finset (Fin m)) × (Finset (Fin m) → Fin m → Finset (Finset (Fin m)))

private abbrev KunenFamilyCode : Type :=
  Σ m : ℕ, KunenLevelPayload m

private noncomputable def natTraceFin (m : ℕ) (X : Set ℕ) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i : Fin m ↦ i.1 ∈ X

private lemma natTraceFin_eq_iff {m : ℕ} {X Y : Set ℕ} :
    natTraceFin m X = natTraceFin m Y ↔ ∀ k < m, (k ∈ X ↔ k ∈ Y) := by
  classical
  simp only [natTraceFin, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h ⟨k, hk⟩ ↦ h k hk⟩

private lemma exists_bound_sep_finset_set (S : Finset (Set ℕ)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Set.InjOn (natTraceFin m) (S : Set (Set ℕ)) := by
  classical
  refine Finset.induction_on S ⟨0, fun _ _ ↦ by simp⟩ fun X T hXT ⟨m₀, hm₀⟩ ↦ ?_
  have hdiff : ∀ Y : T, ∃ k : ℕ, ¬ (k ∈ X ↔ k ∈ Y.1) := fun Y ↦ by
    by_contra! hall; exact hXT ((Set.ext hall) ▸ Y.2)
  choose wit hwit using hdiff
  refine ⟨max m₀ (Finset.univ.sup fun Y : T ↦ wit Y + 1), fun m hm A hA B hB hEq ↦ ?_⟩
  have hm₀' : m₀ ≤ m := (le_max_left _ _).trans hm
  have hiff := natTraceFin_eq_iff.mp hEq
  rcases Finset.mem_insert.mp hA with rfl | hAT <;>
    rcases Finset.mem_insert.mp hB with rfl | hBT
  · rfl
  · have hlt : wit ⟨B, hBT⟩ < m := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Finset.le_sup (f := fun Y : T ↦ wit Y + 1) (Finset.mem_univ ⟨B, hBT⟩)).trans
        ((le_max_right _ _).trans hm))
    exact (hwit ⟨B, hBT⟩ (hiff _ hlt)).elim
  · have hlt : wit ⟨A, hAT⟩ < m := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((Finset.le_sup (f := fun Y : T ↦ wit Y + 1) (Finset.mem_univ ⟨A, hAT⟩)).trans
        ((le_max_right _ _).trans hm))
    exact (hwit ⟨A, hAT⟩ (hiff _ hlt).symm).elim
  · exact hm₀ m hm₀' hAT hBT hEq

private def IsValidKunenFamilyCode (c : KunenFamilyCode) : Prop :=
  (∀ (A : Finset (Fin c.1)) (k : Fin c.1), (c.2.2 A k).card ≤ k.1 + 1) ∧
    ∀ (A : Finset (Fin c.1)) (k₁ k₂ : Fin c.1), k₁ ≤ k₂ → c.2.2 A k₁ ⊆ c.2.2 A k₂

private def kunenRawBoolSet (Z : Set ℕ) : Set KunenFamilyCode :=
  {c : KunenFamilyCode | natTraceFin c.1 Z ∈ c.2.1}

private def kunenRawLinkedSet (Y : Set ℕ) (k : ℕ) (X : Set ℕ) : Set KunenFamilyCode :=
  {c : KunenFamilyCode | IsValidKunenFamilyCode c ∧
    ∀ hk : k < c.1, natTraceFin c.1 X ∈ c.2.2 (natTraceFin c.1 Y) ⟨k, hk⟩}

private lemma kunenRawLinkedSet_mono {Y X : Set ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kunenRawLinkedSet Y k₁ X ⊆ kunenRawLinkedSet Y k₂ X := fun c ⟨hval, hmem⟩ ↦
  ⟨hval, fun hk₂ ↦ hval.2 (natTraceFin c.1 Y) ⟨k₁, lt_of_le_of_lt hk hk₂⟩ ⟨k₂, hk₂⟩ hk
    (hmem (lt_of_le_of_lt hk hk₂))⟩

private lemma finite_kunenFamilyCode_fst_lt (M : ℕ) :
    {c : KunenFamilyCode | c.1 < M}.Finite := by
  classical
  let f : (Σ i : Fin M, KunenLevelPayload i.1) → KunenFamilyCode := fun p ↦ ⟨p.1.1, p.2⟩
  exact (Set.finite_range f).subset fun c hc ↦ ⟨⟨⟨c.1, hc⟩, c.2⟩, rfl⟩

private lemma finite_biInter_kunenRawLinkedSet (Y : Set ℕ) (k : ℕ) (S : Finset (Set ℕ))
    (hcard : k + 2 ≤ S.card) :
    (⋂ X ∈ S, kunenRawLinkedSet Y k X).Finite := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_bound_sep_finset_set S
  refine (finite_kunenFamilyCode_fst_lt (max m₀ (k + 1))).subset fun c hc ↦ ?_
  rw [Set.mem_ofPred_eq]
  by_contra! hge
  obtain ⟨X₀, hX₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨hval, _⟩ := mem_iInter₂.mp hc X₀ hX₀
  have hm₀_le : m₀ ≤ c.1 := (le_max_left _ _).trans hge
  have hk : k < c.1 := lt_of_lt_of_le (Nat.lt_succ_self k) ((le_max_right _ _).trans hge)
  have hinj : Set.InjOn (natTraceFin c.1) (S : Set (Set ℕ)) := hm₀ c.1 hm₀_le
  have himg_sub : S.image (natTraceFin c.1) ⊆ c.2.2 (natTraceFin c.1 Y) ⟨k, hk⟩ := fun A hA ↦ by
    rcases Finset.mem_image.mp hA with ⟨X, hXS, rfl⟩
    exact (mem_iInter₂.mp hc X hXS).2 hk
  have hle_k : S.card ≤ k + 1 := by
    rw [← Finset.card_image_iff.mpr hinj]
    exact (Finset.card_le_card himg_sub).trans (hval.1 (natTraceFin c.1 Y) ⟨k, hk⟩)
  omega

private lemma infinite_kunenRawIntersection
    (Kpos Kneg : Finset (Set ℕ)) (hK : Disjoint Kpos Kneg)
    (rows : Finset (Set ℕ)) (kOf : Set ℕ → ℕ) (colsOf : Set ℕ → Finset (Set ℕ))
    (hcols : ∀ Y ∈ rows, (colsOf Y).card ≤ kOf Y + 1) :
    (((⋂ Z ∈ Kpos, kunenRawBoolSet Z) ∩ (⋂ Z ∈ Kneg, (kunenRawBoolSet Z)ᶜ)) ∩
      (⋂ Y ∈ rows, ⋂ X ∈ colsOf Y, kunenRawLinkedSet Y (kOf Y) X)).Infinite := by
  classical
  obtain ⟨mB, hmB⟩ := exists_bound_sep_finset_set (Kpos ∪ Kneg)
  obtain ⟨mR, hmR⟩ := exists_bound_sep_finset_set rows
  let Kmax : ℕ := rows.sup fun Y ↦ kOf Y + 1
  let mBase : ℕ := max Kmax (max mB mR)
  let mkCode : ℕ → KunenFamilyCode := fun n ↦
    let m := mBase + n
    ⟨m, Kpos.image (natTraceFin m), fun A k ↦
      if hY : ∃ Y ∈ rows, natTraceFin m Y = A then
        if kOf hY.choose ≤ k.1 then (colsOf hY.choose).image (natTraceFin m) else ∅
      else ∅⟩
  have hmk_inj : Injective mkCode := fun n₁ n₂ h ↦ by
    have h1 := congrArg Sigma.fst h
    dsimp only [mkCode] at h1
    omega
  refine (Set.infinite_range_of_injective hmk_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  let m := mBase + n
  have hm_ge : mBase ≤ m := Nat.le_add_right mBase n
  have hmB_le : mB ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm_ge
  have hmR_le : mR ≤ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hm_ge
  have hval : IsValidKunenFamilyCode (mkCode n) := by
    refine ⟨fun A k ↦ ?_, fun A k₁ k₂ hk₁₂ ↦ ?_⟩
    · dsimp only [mkCode]
      split_ifs with hY hkY
      · exact Finset.card_image_le.trans
          ((hcols hY.choose hY.choose_spec.1).trans (Nat.add_le_add_right hkY 1))
      · simp
      · simp
    · dsimp only [mkCode]
      split_ifs with hY hk₁ hk₂
      · exact Subset.rfl
      · exact absurd (hk₁.trans hk₁₂) hk₂
      · exact Finset.empty_subset _
      · exact Finset.empty_subset _
      · exact Finset.empty_subset _
  refine ⟨⟨mem_iInter₂.mpr fun Z hZ ↦ Finset.mem_image_of_mem (natTraceFin m) hZ,
      mem_iInter₂.mpr fun Z hZ hmem ↦ ?_⟩,
    mem_iInter₂.mpr fun Y hY ↦ mem_iInter₂.mpr fun X hX ↦ ⟨hval, fun _ ↦ ?_⟩⟩
  · rcases Finset.mem_image.mp hmem with ⟨Z', hZ', hEq⟩
    have hZZ' : Z' = Z :=
      hmB m hmB_le (Finset.mem_union_left _ hZ') (Finset.mem_union_right _ hZ) hEq
    exact Finset.disjoint_left.mp hK hZ' (hZZ'.symm ▸ hZ)
  · dsimp only [mkCode]
    have hEx : ∃ Y' ∈ rows, natTraceFin m Y' = natTraceFin m Y := ⟨Y, hY, rfl⟩
    rw [dite_eq_left hEx]
    have hY_eq : hEx.choose = Y := hmR m hmR_le hEx.choose_spec.1 hY hEx.choose_spec.2
    rw [hY_eq, ite_eq_left (le_rfl : kOf Y ≤ kOf Y)]
    exact Finset.mem_image_of_mem (natTraceFin m) hX

private noncomputable def kunenFamilyCodeEquiv : KunenFamilyCode ≃ ℕ := by
  classical
  have : Countable KunenFamilyCode := inferInstance
  have : Infinite KunenFamilyCode :=
    Infinite.of_injective (fun m : ℕ ↦ (⟨m, ∅, fun _ _ ↦ ∅⟩ : KunenFamilyCode))
      fun _ _ h ↦ congrArg Sigma.fst h
  have hcard : #KunenFamilyCode = #ℕ :=
    (le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk KunenFamilyCode)).trans
      Cardinal.mk_nat.symm
  exact Classical.choice (Cardinal.eq.mp hcard)

private noncomputable def kunenBoolSet (Z : Set ℕ) : Set ℕ :=
  kunenFamilyCodeEquiv.symm ⁻¹' kunenRawBoolSet Z

private noncomputable def kunenMatrixSet (Y : Set ℕ) (k : ℕ) (X : Set ℕ) : Set ℕ :=
  kunenFamilyCodeEquiv.symm ⁻¹' kunenRawLinkedSet Y k X

private lemma kunenMatrixSet_mono {Y X : Set ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kunenMatrixSet Y k₁ X ⊆ kunenMatrixSet Y k₂ X :=
  preimage_mono (kunenRawLinkedSet_mono hk)

private lemma finite_biInter_kunenMatrixSet (Y : Set ℕ) (k : ℕ) (S : Finset (Set ℕ))
    (hcard : k + 2 ≤ S.card) :
    (⋂ X ∈ S, kunenMatrixSet Y k X).Finite := by
  have heq : (⋂ X ∈ S, kunenMatrixSet Y k X) =
      kunenFamilyCodeEquiv '' (⋂ X ∈ S, kunenRawLinkedSet Y k X) := by
    ext n
    simp only [kunenMatrixSet, mem_iInter, mem_preimage, mem_image]
    exact ⟨fun h ↦ ⟨kunenFamilyCodeEquiv.symm n, h, kunenFamilyCodeEquiv.apply_symm_apply n⟩,
      fun ⟨c, hc, hcn⟩ ↦ hcn ▸ by simpa using hc⟩
  rw [heq]
  exact (finite_biInter_kunenRawLinkedSet Y k S hcard).image kunenFamilyCodeEquiv

private lemma infinite_kunenIntersection
    (Kpos Kneg : Finset (Set ℕ)) (hK : Disjoint Kpos Kneg)
    (rows : Finset (Set ℕ)) (kOf : Set ℕ → ℕ) (colsOf : Set ℕ → Finset (Set ℕ))
    (hcols : ∀ Y ∈ rows, (colsOf Y).card ≤ kOf Y + 1) :
    (((⋂ Z ∈ Kpos, kunenBoolSet Z) ∩ (⋂ Z ∈ Kneg, (kunenBoolSet Z)ᶜ)) ∩
      (⋂ Y ∈ rows, ⋂ X ∈ colsOf Y, kunenMatrixSet Y (kOf Y) X)).Infinite := by
  refine ((infinite_kunenRawIntersection Kpos Kneg hK rows kOf colsOf hcols).image
    kunenFamilyCodeEquiv.injective.injOn).mono ?_
  rintro _ ⟨c, ⟨⟨hcpos, hcneg⟩, hclink⟩, rfl⟩
  refine ⟨⟨mem_iInter₂.mpr fun Z hZ ↦ ?_, mem_iInter₂.mpr fun Z hZ ↦ ?_⟩,
    mem_iInter₂.mpr fun Y hY ↦ mem_iInter₂.mpr fun X hX ↦ ?_⟩
  · simpa [kunenBoolSet] using mem_iInter₂.mp hcpos Z hZ
  · simpa [kunenBoolSet] using mem_iInter₂.mp hcneg Z hZ
  · simpa [kunenMatrixSet] using mem_iInter₂.mp (mem_iInter₂.mp hclink Y hY) X hX

end KunenCodeMatrix

section KunenLinkedIndepStep

private def finsetInterFilter (g : Set ℕ → Set ℕ) : Filter ℕ :=
  ⨅ K : Finset (Set ℕ), 𝓟 (⋂ Z ∈ K, g Z)

private lemma mem_finsetInterFilter_self (g : Set ℕ → Set ℕ) (Z : Set ℕ) :
    g Z ∈ finsetInterFilter g :=
  Filter.mem_iInf_of_mem {Z} (by simp)

private lemma mem_finsetInterFilter_iff {g : Set ℕ → Set ℕ} {t : Set ℕ} :
    t ∈ finsetInterFilter g ↔ ∃ K : Finset (Set ℕ), (⋂ Z ∈ K, g Z) ⊆ t := by
  classical
  have hdir : Directed (· ≥ ·) (fun K : Finset (Set ℕ) ↦ 𝓟 (⋂ Z ∈ K, g Z)) := fun K₁ K₂ ↦
    ⟨K₁ ∪ K₂,
      Filter.principal_mono.mpr fun x hx ↦
        mem_iInter₂.mpr fun Z hZ ↦ mem_iInter₂.mp hx Z (Finset.mem_union_left _ hZ),
      Filter.principal_mono.mpr fun x hx ↦
        mem_iInter₂.mpr fun Z hZ ↦ mem_iInter₂.mp hx Z (Finset.mem_union_right _ hZ)⟩
  simpa [finsetInterFilter] using Filter.mem_iInf_of_directed hdir t

private noncomputable def kunenLinkedAtom (rows : Finset (Set ℕ)) (kOf : Set ℕ → ℕ)
    (colsOf : Set ℕ → Finset (Set ℕ)) : Set ℕ :=
  ⋂ Y ∈ rows, ⋂ X ∈ colsOf Y, kunenMatrixSet Y (kOf Y) X

private def IsLinkedIndepMod (F : Filter ℕ) (R : Set (Set ℕ)) : Prop :=
  ∀ (S : Set ℕ), S ∈ F →
    ∀ (rows : Finset (Set ℕ)), (rows : Set (Set ℕ)) ⊆ R →
    ∀ (kOf : Set ℕ → ℕ) (colsOf : Set ℕ → Finset (Set ℕ)),
      (∀ Y ∈ rows, (colsOf Y).card ≤ kOf Y + 1) →
      (S ∩ kunenLinkedAtom rows kOf colsOf).Nonempty

private lemma IsLinkedIndepMod.neBot {F : Filter ℕ} {R : Set (Set ℕ)}
    (h : IsLinkedIndepMod F R) : F.NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  obtain ⟨x, hx, _⟩ := h ∅ (Filter.empty_mem_iff_bot.mpr hbot) ∅ (by simp)
    (fun _ ↦ 0) (fun _ ↦ ∅) (by simp)
  exact hx

private noncomputable def kunenSignedFilter (η : Set ℕ → Bool) : Filter ℕ :=
  Filter.cofinite ⊓
    finsetInterFilter (fun Z ↦ if η Z then kunenBoolSet Z else (kunenBoolSet Z)ᶜ)

private lemma mem_kunenSignedFilter_bool (η : Set ℕ → Bool) (Z : Set ℕ) :
    (if η Z then kunenBoolSet Z else (kunenBoolSet Z)ᶜ) ∈ kunenSignedFilter η :=
  Filter.mem_inf_of_right (mem_finsetInterFilter_self _ Z)

private lemma kunenSignedFilter_le_cofinite (η : Set ℕ → Bool) :
    kunenSignedFilter η ≤ Filter.cofinite :=
  inf_le_left

private lemma isLinkedIndepMod_kunenSignedFilter (η : Set ℕ → Bool) :
    IsLinkedIndepMod (kunenSignedFilter η) Set.univ := by
  classical
  intro S hS rows _ kOf colsOf hcols
  rw [kunenSignedFilter, Filter.mem_inf_iff_superset] at hS
  rcases hS with ⟨S₁, hS₁, S₂, hS₂, hsub⟩
  rcases mem_finsetInterFilter_iff.mp hS₂ with ⟨K, hK_sub⟩
  let Kpos : Finset (Set ℕ) := K.filter fun Z ↦ η Z = true
  let Kneg : Finset (Set ℕ) := K.filter fun Z ↦ η Z = false
  have hKdisj : Disjoint Kpos Kneg := Finset.disjoint_left.mpr fun Z h1 h2 ↦ by
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    simp [h1'] at h2'
  have hinf := infinite_kunenIntersection Kpos Kneg hKdisj rows kOf colsOf hcols
  obtain ⟨n, ⟨⟨hn_pos, hn_neg⟩, hn_link⟩, hn_S₁⟩ :=
    (hinf.sdiff (Filter.mem_cofinite.mp hS₁)).nonempty
  refine ⟨n, hsub ⟨Classical.not_not.mp hn_S₁, hK_sub (mem_iInter₂.mpr fun Z hZK ↦ ?_)⟩, hn_link⟩
  cases hη : η Z
  · simpa [hη] using mem_iInter₂.mp hn_neg Z (Finset.mem_filter.mpr ⟨hZK, hη⟩)
  · simpa [hη] using mem_iInter₂.mp hn_pos Z (Finset.mem_filter.mpr ⟨hZK, hη⟩)

private lemma exists_step_set {F : Filter ℕ} {R : Set (Set ℕ)}
    (hF : IsLinkedIndepMod F R) (A : Set ℕ) :
    ∃ (F' : Filter ℕ) (V : Finset (Set ℕ)),
      (V : Set (Set ℕ)) ⊆ R ∧ F' ≤ F ∧ (A ∈ F' ∨ Aᶜ ∈ F') ∧
      IsLinkedIndepMod F' (R \ (V : Set (Set ℕ))) := by
  classical
  by_cases hA : IsLinkedIndepMod (F ⊓ 𝓟 A) R
  · exact ⟨F ⊓ 𝓟 A, ∅, by simp, inf_le_left,
      Or.inl (Filter.mem_inf_of_right (Filter.mem_principal_self A)), by simpa using hA⟩
  · unfold IsLinkedIndepMod at hA
    push Not at hA
    rcases hA with ⟨S₀, hS₀, rows₀, hrows₀, kOf₀, colsOf₀, hcols₀, hempty⟩
    rw [Filter.mem_inf_principal] at hS₀
    let W : Set ℕ := {x | x ∈ A → x ∈ S₀} ∩ kunenLinkedAtom rows₀ kOf₀ colsOf₀
    have hW_compl : W ⊆ Aᶜ := fun x ⟨hxS, hxL⟩ hxA ↦ by
      have hx_mem : x ∈ S₀ ∩ kunenLinkedAtom rows₀ kOf₀ colsOf₀ := ⟨hxS hxA, hxL⟩
      rw [hempty] at hx_mem
      exact hx_mem
    refine ⟨F ⊓ 𝓟 W, rows₀, hrows₀, inf_le_left,
      Or.inr (mem_of_superset (Filter.mem_inf_of_right (Filter.mem_principal_self W)) hW_compl),
      fun S hS rows hrows kOf colsOf hcols ↦ ?_⟩
    rw [Filter.mem_inf_principal] at hS
    have hdisj : Disjoint rows₀ rows := Finset.disjoint_right.mpr fun _ hY ↦ (hrows hY).2
    let kComb : Set ℕ → ℕ := fun Y ↦ if Y ∈ rows₀ then kOf₀ Y else kOf Y
    let cComb : Set ℕ → Finset (Set ℕ) := fun Y ↦ if Y ∈ rows₀ then colsOf₀ Y else colsOf Y
    have hcComb : ∀ Y ∈ rows₀ ∪ rows, (cComb Y).card ≤ kComb Y + 1 := fun Y hY ↦ by
      rcases Finset.mem_union.mp hY with hY₀ | hY₁
      · simpa [cComb, kComb, hY₀] using hcols₀ Y hY₀
      · have hnot : Y ∉ rows₀ := Finset.disjoint_right.mp hdisj hY₁
        simpa [cComb, kComb, hnot] using hcols Y hY₁
    have hrows_comb : ((rows₀ ∪ rows : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ R := by
      rw [Finset.coe_union]; exact union_subset hrows₀ (hrows.trans Set.sdiff_subset)
    obtain ⟨n, ⟨hnS, hnS₀⟩, hn_atom⟩ := hF _ (inter_mem hS hS₀) (rows₀ ∪ rows) hrows_comb
      kComb cComb hcComb
    have hn_atom₀ : n ∈ kunenLinkedAtom rows₀ kOf₀ colsOf₀ :=
      mem_iInter₂.mpr fun Y hY ↦ mem_iInter₂.mpr fun X hX ↦ by
        have hmem := mem_iInter₂.mp hn_atom Y (Finset.mem_union_left _ hY)
        simpa [kComb, cComb, hY] using mem_iInter₂.mp hmem X (by simpa [cComb, hY] using hX)
    have hn_atom₁ : n ∈ kunenLinkedAtom rows kOf colsOf :=
      mem_iInter₂.mpr fun Y hY ↦ mem_iInter₂.mpr fun X hX ↦ by
        have hnot : Y ∉ rows₀ := Finset.disjoint_right.mp hdisj hY
        have hmem := mem_iInter₂.mp hn_atom Y (Finset.mem_union_right _ hY)
        simpa [kComb, cComb, hnot] using mem_iInter₂.mp hmem X (by simpa [cComb, hnot] using hX)
    exact ⟨n, hnS ⟨hnS₀, hn_atom₀⟩, hn_atom₁⟩

private noncomputable def kunenOKWitness (Y₀ : Set ℕ) (D : ℕ → Set ℕ) (X : Set ℕ) : Set ℕ :=
  (⋂ k : ℕ, D k) ∪ ⋃ k : ℕ, ((D k \ D (k + 1)) ∩ kunenMatrixSet Y₀ k X)

private lemma finite_biInter_kunenOKWitness_sdiff (Y₀ : Set ℕ) {D : ℕ → Set ℕ} (hD : Antitone D)
    (n : ℕ) (S : Finset (Set ℕ)) (hcard : S.card = n + 1) :
    ((⋂ X ∈ S, kunenOKWitness Y₀ D X) \ D n).Finite := by
  classical
  cases n with
  | zero =>
    obtain ⟨X₀, hX₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine Set.finite_empty.subset fun x ⟨hxB, hxD₀⟩ ↦ hxD₀ ?_
    rcases mem_iInter₂.mp hxB X₀ hX₀ with hx_inf | hx_un
    · exact mem_iInter.mp hx_inf 0
    · obtain ⟨k, ⟨hxDk, _⟩, _⟩ := mem_iUnion.mp hx_un
      exact hD (Nat.zero_le k) hxDk
  | succ m =>
    refine ((Finset.range (m + 1)).finite_toSet.biUnion fun j hj ↦
      finite_biInter_kunenMatrixSet Y₀ j S (by
        have := Finset.mem_range.mp hj; omega)).subset fun x ⟨hxB, hxDm⟩ ↦ ?_
    obtain ⟨X₀, hX₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hxD₀ : x ∈ D 0 := by
      rcases mem_iInter₂.mp hxB X₀ hX₀ with hx_inf | hx_un
      · exact mem_iInter.mp hx_inf 0
      · obtain ⟨k, ⟨hxDk, _⟩, _⟩ := mem_iUnion.mp hx_un
        exact hD (Nat.zero_le k) hxDk
    have hex_not : ∃ r : ℕ, x ∉ D (r + 1) := ⟨m, hxDm⟩
    let j : ℕ := Nat.find hex_not
    have hj_not : x ∉ D (j + 1) := Nat.find_spec hex_not
    have hj_le : j ≤ m := Nat.find_min' hex_not hxDm
    have hj_mem : x ∈ D j := by
      rcases hj_eq : j with _ | j'
      · exact hxD₀
      · exact Classical.not_not.mp (Nat.find_min hex_not (by omega : j' < j))
    refine mem_iUnion₂.mpr
      ⟨j, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)),
      mem_iInter₂.mpr fun X hXS ↦ ?_⟩
    rcases mem_iInter₂.mp hxB X hXS with hx_inf | hx_un
    · exact (hj_not (mem_iInter.mp hx_inf (j + 1))).elim
    · obtain ⟨k, ⟨hxDk, hxDk1⟩, hxk⟩ := mem_iUnion.mp hx_un
      have hkj : k = j := by
        rcases lt_trichotomy k j with hlt | rfl | hgt
        · exact (hxDk1 (hD hlt hj_mem)).elim
        · rfl
        · exact (hj_not (hD hgt hxDk)).elim
      exact hkj ▸ hxk

private lemma isLinkedIndepMod_step_antitone {F : Filter ℕ} {R : Set (Set ℕ)}
    (hF : IsLinkedIndepMod F R) {Y₀ : Set ℕ} (hY₀ : Y₀ ∈ R) {D : ℕ → Set ℕ}
    (hD_anti : Antitone D) (hD_mem : ∀ k, D k ∈ F) :
    IsLinkedIndepMod (F ⊓ finsetInterFilter (kunenOKWitness Y₀ D)) (R \ {Y₀}) := by
  classical
  intro S hS rows hrows kOf colsOf hcols
  rw [Filter.mem_inf_iff_superset] at hS
  rcases hS with ⟨S₁, hS₁, S₂, hS₂, hsub⟩
  rcases mem_finsetInterFilter_iff.mp hS₂ with ⟨K, hK_sub⟩
  have hY₀_notMem : Y₀ ∉ rows := fun h ↦ (hrows h).2 rfl
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · obtain ⟨n, hnS₁, hn_atom⟩ := hF S₁ hS₁ rows (hrows.trans Set.sdiff_subset) kOf colsOf hcols
    exact ⟨n, hsub ⟨hnS₁, hK_sub (by simp)⟩, hn_atom⟩
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, K.card = q + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hK_ne).ne'
    let kComb : Set ℕ → ℕ := fun Y ↦ if Y = Y₀ then q else kOf Y
    let cComb : Set ℕ → Finset (Set ℕ) := fun Y ↦ if Y = Y₀ then K else colsOf Y
    have hcComb : ∀ Y ∈ insert Y₀ rows, (cComb Y).card ≤ kComb Y + 1 := fun Y hY ↦ by
      rcases Finset.mem_insert.mp hY with rfl | hYr
      · simp [cComb, kComb, hq]
      · have hne : Y ≠ Y₀ := fun heq ↦ hY₀_notMem (heq ▸ hYr)
        simpa [cComb, kComb, hne] using hcols Y hYr
    have hrows_ins : ((insert Y₀ rows : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ R := by
      rw [Finset.coe_insert, insert_subset_iff]; exact ⟨hY₀, hrows.trans Set.sdiff_subset⟩
    obtain ⟨n, ⟨hnS₁, hnDq⟩, hn_atom⟩ := hF (S₁ ∩ D q) (inter_mem hS₁ (hD_mem q))
      (insert Y₀ rows) hrows_ins kComb cComb hcComb
    have hn_atom_rows : n ∈ kunenLinkedAtom rows kOf colsOf :=
      mem_iInter₂.mpr fun Y hY ↦ mem_iInter₂.mpr fun X hX ↦ by
        have hne : Y ≠ Y₀ := fun heq ↦ hY₀_notMem (heq ▸ hY)
        have hmem := mem_iInter₂.mp hn_atom Y (Finset.mem_insert_of_mem hY)
        simpa [kComb, cComb, hne] using mem_iInter₂.mp hmem X (by simpa [cComb, hne] using hX)
    have hn_Y₀ : ∀ X ∈ K, n ∈ kunenMatrixSet Y₀ q X := fun X hXK ↦ by
      have hmem := mem_iInter₂.mp hn_atom Y₀ (Finset.mem_insert_self Y₀ rows)
      simpa [kComb, cComb] using mem_iInter₂.mp hmem X (by simpa [cComb] using hXK)
    refine ⟨n, hsub ⟨hnS₁, hK_sub (mem_iInter₂.mpr fun X hXK ↦ ?_)⟩, hn_atom_rows⟩
    by_cases hallD : ∀ k : ℕ, n ∈ D k
    · exact Or.inl (mem_iInter.mpr hallD)
    · push Not at hallD
      let r : ℕ := Nat.find hallD
      have hr_not : n ∉ D r := Nat.find_spec hallD
      have hq_lt_r : q < r := by by_contra! hle; exact hr_not (hD_anti hle hnDq)
      obtain ⟨j, hrj⟩ : ∃ j : ℕ, r = j + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hj_ge_q : q ≤ j := by omega
      have hnDj : n ∈ D j := Classical.not_not.mp (Nat.find_min hallD (by omega : j < r))
      exact Or.inr (mem_iUnion.mpr ⟨j, ⟨hnDj, hrj ▸ hr_not⟩,
        kunenMatrixSet_mono hj_ge_q (hn_Y₀ X hXK)⟩)

end KunenLinkedIndepStep

section KunenTransfiniteFamily

private abbrev KunenStage : Type := (𝔠 : Cardinal.{0}).ord.ToType

private lemma cardinal_mk_kunenStage : #KunenStage = 𝔠 := by
  rw [Cardinal.mk_toType, Cardinal.card_ord]

private lemma card_lt_continuum_of_stage (α : KunenStage) :
    #{β : KunenStage // β < α} < 𝔠 := by
  let o : Ordinal.{0} := (Ordinal.ToType.mk.symm α).1
  have ho : o < (𝔠 : Cardinal.{0}).ord := (Ordinal.ToType.mk.symm α).2
  have hcard : o.card < 𝔠 := Cardinal.lt_ord.mp ho
  have heq : #{β : KunenStage // β < α} = #o.ToType := Cardinal.mk_congr
    { toFun := fun x ↦ Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm x.1).1,
        (Ordinal.ToType.mk.symm.lt_iff_lt).mpr x.2⟩
      invFun := fun y ↦ ⟨Ordinal.ToType.mk ⟨(Ordinal.ToType.mk.symm y).1,
        (Ordinal.ToType.mk.symm y).2.trans ho⟩, by
        rw [← Ordinal.ToType.mk.apply_symm_apply α, Ordinal.ToType.mk.lt_iff_lt]
        exact (Ordinal.ToType.mk.symm y).2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by simp }
  simpa [Cardinal.mk_toType, heq] using hcard

private lemma card_iic_lt_continuum_of_stage (β₀ : KunenStage) :
    #{α : KunenStage // α ≤ β₀} < 𝔠 := by
  have hlim : Order.IsSuccLimit (𝔠 : Cardinal.{0}).ord :=
    Cardinal.isSuccLimit_ord Cardinal.aleph0_le_continuum
  let o₀ : Ordinal.{0} := (Ordinal.ToType.mk.symm β₀).1
  have ho₁ : o₀ + 1 < (𝔠 : Cardinal.{0}).ord := hlim.add_one_lt (Ordinal.ToType.mk.symm β₀).2
  let β₁ : KunenStage := Ordinal.ToType.mk ⟨o₀ + 1, mem_Iio.mpr ho₁⟩
  have hβ₀_lt : β₀ < β₁ := by
    rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply, ← Subtype.coe_lt_coe]
    exact Order.lt_add_one_iff.mpr le_rfl
  have hinj : Injective (fun x : {α : KunenStage // α ≤ β₀} ↦
      (⟨x.1, lt_of_le_of_lt x.2 hβ₀_lt⟩ : {α : KunenStage // α < β₁})) :=
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : {α // α < β₁} → KunenStage) h)
  exact (Cardinal.mk_le_of_injective hinj).trans_lt (card_lt_continuum_of_stage β₁)

private lemma exists_kunenStage_gt_seq (s : ℕ → KunenStage) :
    ∃ β₀ : KunenStage, ∀ n : ℕ, s n < β₀ := by
  have hcof : #ℕ < (𝔠 : Cardinal.{0}).ord.cof := by
    rw [Cardinal.mk_nat, ← Cardinal.two_power_aleph0]
    exact Cardinal.lt_cof_ord_power le_rfl one_lt_two
  let f : ℕ → Ordinal.{0} := fun n ↦ (Ordinal.ToType.mk.symm (s n)).1
  have hsup : ⨆ n : ℕ, f n + 1 < (𝔠 : Cardinal.{0}).ord :=
    Ordinal.iSup_add_one_lt_of_lt_cof hcof fun n ↦ (Ordinal.ToType.mk.symm (s n)).2
  refine ⟨Ordinal.ToType.mk ⟨_, hsup⟩, fun n ↦ ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact Subtype.coe_lt_coe.mp
    ((Order.lt_add_one_iff.mpr le_rfl).trans_le (le_ciSup Ordinal.bddAbove_of_small n))

private abbrev KunenTask : Type := Set ℕ ⊕ ((ℕ → Set ℕ) × KunenStage)

private noncomputable def kunenTaskEquiv : KunenStage ≃ KunenTask := by
  have hset : #(Set ℕ) = 𝔠 := by simp
  have hseq : #(ℕ → Set ℕ) = 𝔠 := by
    rw [Cardinal.mk_arrow, Cardinal.mk_nat, hset, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.continuum_power_aleph0]
  have htask : #KunenTask = 𝔠 := by
    rw [Cardinal.mk_sum, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.lift_id, Cardinal.lift_id, hset, hseq, cardinal_mk_kunenStage,
      Cardinal.mul_eq_self Cardinal.aleph0_le_continuum,
      Cardinal.add_eq_self Cardinal.aleph0_le_continuum]
  exact Classical.choice (Cardinal.eq.mp (cardinal_mk_kunenStage.trans htask.symm))

private lemma exists_kunenStage_gt_inr (D : ℕ → Set ℕ) (β₀ : KunenStage) :
    ∃ α : KunenStage, β₀ < α ∧ ∃ γ : KunenStage, kunenTaskEquiv α = Sum.inr (D, γ) := by
  by_contra! hall
  have hle_β₀ : ∀ γ : KunenStage, kunenTaskEquiv.symm (Sum.inr (D, γ)) ≤ β₀ := fun γ ↦ by
    by_contra! hlt
    exact hall (kunenTaskEquiv.symm (Sum.inr (D, γ))) hlt γ (kunenTaskEquiv.apply_symm_apply _)
  let g : KunenStage → {α : KunenStage // α ≤ β₀} := fun γ ↦
    ⟨kunenTaskEquiv.symm (Sum.inr (D, γ)), hle_β₀ γ⟩
  have hg_inj : Injective g := fun _ _ h ↦
    (Prod.mk.inj (Sum.inr.inj (kunenTaskEquiv.symm.injective (congrArg Subtype.val h)))).2
  exact not_lt_of_ge
    (cardinal_mk_kunenStage.symm.trans_le (Cardinal.mk_le_of_injective hg_inj))
    (card_iic_lt_continuum_of_stage β₀)

private noncomputable def kunenSingleStep (F_lt : Filter ℕ) (used_lt : Set (Set ℕ))
    (task : KunenTask) : Filter ℕ × Finset (Set ℕ) := by
  classical
  exact match task with
  | Sum.inl A =>
    if h : ∃ (F' : Filter ℕ) (V : Finset (Set ℕ)),
        (V : Set (Set ℕ)) ⊆ used_ltᶜ ∧ F' ≤ F_lt ∧ (A ∈ F' ∨ Aᶜ ∈ F') ∧
        IsLinkedIndepMod F' (used_ltᶜ \ (V : Set (Set ℕ))) then
      (h.choose, h.choose_spec.choose)
    else (F_lt, ∅)
  | Sum.inr (D, _) =>
    if h : Antitone D ∧ (∀ k, D k ∈ F_lt) ∧ used_ltᶜ.Nonempty then
      let Y₀ : Set ℕ := h.2.2.choose
      (F_lt ⊓ finsetInterFilter (kunenOKWitness Y₀ D), {Y₀})
    else (F_lt, ∅)

private lemma kunenSingleStep_fst_le (F_lt : Filter ℕ) (used_lt : Set (Set ℕ))
    (task : KunenTask) :
    (kunenSingleStep F_lt used_lt task).1 ≤ F_lt := by
  classical
  unfold kunenSingleStep
  cases task with
  | inl A =>
    dsimp only
    split_ifs with h
    · exact h.choose_spec.choose_spec.2.1
    · exact le_rfl
  | inr p =>
    rcases p with ⟨D, _⟩
    dsimp only
    split_ifs
    · exact inf_le_left
    · exact le_rfl

private lemma kunenSingleStep_inl {F_lt : Filter ℕ} {used_lt : Set (Set ℕ)} {A : Set ℕ}
    (h : ∃ (F' : Filter ℕ) (V : Finset (Set ℕ)),
      (V : Set (Set ℕ)) ⊆ used_ltᶜ ∧ F' ≤ F_lt ∧ (A ∈ F' ∨ Aᶜ ∈ F') ∧
      IsLinkedIndepMod F' (used_ltᶜ \ (V : Set (Set ℕ)))) :
    kunenSingleStep F_lt used_lt (Sum.inl A) = (h.choose, h.choose_spec.choose) := by
  classical
  unfold kunenSingleStep
  dsimp only
  rw [dite_eq_left h]

private lemma kunenSingleStep_inr_pos {F_lt : Filter ℕ} {used_lt : Set (Set ℕ)}
    {D : ℕ → Set ℕ} {γ : KunenStage}
    (h : Antitone D ∧ (∀ k, D k ∈ F_lt) ∧ used_ltᶜ.Nonempty) :
    kunenSingleStep F_lt used_lt (Sum.inr (D, γ)) =
      (F_lt ⊓ finsetInterFilter (kunenOKWitness h.2.2.choose D), {h.2.2.choose}) := by
  classical
  unfold kunenSingleStep
  dsimp only
  rw [dite_eq_left h]

private lemma kunenSingleStep_inr_neg {F_lt : Filter ℕ} {used_lt : Set (Set ℕ)}
    {D : ℕ → Set ℕ} {γ : KunenStage}
    (h : ¬ (Antitone D ∧ (∀ k, D k ∈ F_lt) ∧ used_ltᶜ.Nonempty)) :
    kunenSingleStep F_lt used_lt (Sum.inr (D, γ)) = (F_lt, ∅) := by
  classical
  unfold kunenSingleStep
  dsimp only
  rw [dite_eq_right h]

private noncomputable def kunenStageState (η : Set ℕ → Bool) :
    KunenStage → Filter ℕ × Finset (Set ℕ) :=
  WellFounded.fix
    (IsWellOrder.wf : WellFounded (· < · : KunenStage → KunenStage → Prop))
    fun α rec ↦
      kunenSingleStep
        (kunenSignedFilter η ⊓ ⨅ β : {β : KunenStage // β < α}, (rec β.1 β.2).1)
        (⋃ β : {β : KunenStage // β < α}, ((rec β.1 β.2).2 : Set (Set ℕ)))
        (kunenTaskEquiv α)

private noncomputable def kunenPreFilter (η : Set ℕ → Bool) (α : KunenStage) : Filter ℕ :=
  kunenSignedFilter η ⊓ ⨅ β : {β : KunenStage // β < α}, (kunenStageState η β.1).1

private noncomputable def kunenUsedLt (η : Set ℕ → Bool) (α : KunenStage) : Set (Set ℕ) :=
  ⋃ β : {β : KunenStage // β < α}, ((kunenStageState η β.1).2 : Set (Set ℕ))

private lemma kunenStageState_eq (η : Set ℕ → Bool) (α : KunenStage) :
    kunenStageState η α =
      kunenSingleStep (kunenPreFilter η α) (kunenUsedLt η α) (kunenTaskEquiv α) := by
  unfold kunenStageState
  rw [WellFounded.fix_eq]
  rfl

private lemma kunenStageState_le_preFilter (η : Set ℕ → Bool) (α : KunenStage) :
    (kunenStageState η α).1 ≤ kunenPreFilter η α := by
  rw [kunenStageState_eq]
  exact kunenSingleStep_fst_le _ _ _

private lemma kunenStageState_le_base (η : Set ℕ → Bool) (α : KunenStage) :
    (kunenStageState η α).1 ≤ kunenSignedFilter η :=
  (kunenStageState_le_preFilter η α).trans inf_le_left

private lemma kunenStageState_antitone (η : Set ℕ → Bool) {β α : KunenStage} (hβα : β ≤ α) :
    (kunenStageState η α).1 ≤ (kunenStageState η β).1 := by
  rcases eq_or_lt_of_le hβα with rfl | hlt
  · exact le_rfl
  · exact (kunenStageState_le_preFilter η α).trans
      (inf_le_right.trans
        (iInf_le (fun γ : {γ : KunenStage // γ < α} ↦ (kunenStageState η γ.1).1) ⟨β, hlt⟩))

private lemma nonempty_compl_kunenUsedLt (η : Set ℕ → Bool) (α : KunenStage) :
    (kunenUsedLt η α)ᶜ.Nonempty := by
  by_contra hempty
  rw [Set.nonempty_compl, Classical.not_not] at hempty
  have hsurj : Surjective
      (fun p : Σ β : {β : KunenStage // β < α}, (kunenStageState η β.1).2 ↦ (p.2 : Set ℕ)) :=
    fun X ↦ by
      rcases mem_iUnion.mp (hempty ▸ mem_univ X) with ⟨β, hβ⟩
      exact ⟨⟨β, ⟨X, hβ⟩⟩, rfl⟩
  have h1 : #(Set ℕ) ≤ #(Σ β : {β : KunenStage // β < α}, (kunenStageState η β.1).2) :=
    Cardinal.mk_le_of_surjective hsurj
  let I := {β : KunenStage // β < α}
  have h2 : #(Σ β : I, (kunenStageState η β.1).2) ≤ max #I ℵ₀ := by
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun β : I ↦ #((kunenStageState η β.1).2))
        ≤ Cardinal.sum (fun _ : I ↦ (ℵ₀ : Cardinal.{0})) :=
          Cardinal.sum_le_sum _ _ fun _ ↦ (Cardinal.lt_aleph0_iff_fintype.mpr ⟨inferInstance⟩).le
      _ = #I * ℵ₀ := Cardinal.sum_const' I ℵ₀
      _ ≤ max #I ℵ₀ * max #I ℵ₀ := mul_le_mul' (le_max_left _ _) (le_max_right _ _)
      _ = max #I ℵ₀ := Cardinal.mul_eq_self (le_max_right #I ℵ₀)
  have hlt : max #I ℵ₀ < 𝔠 := max_lt (card_lt_continuum_of_stage α) Cardinal.aleph0_lt_continuum
  have hc : #(Set ℕ) = 𝔠 := by simp
  exact not_lt_of_ge (h1.trans h2) (hc ▸ hlt)

private lemma isLinkedIndepMod_kunenPreFilter_and_stage (η : Set ℕ → Bool) (α : KunenStage) :
    IsLinkedIndepMod (kunenPreFilter η α) (kunenUsedLt η α)ᶜ ∧
      IsLinkedIndepMod (kunenStageState η α).1
        ((kunenUsedLt η α)ᶜ \ ((kunenStageState η α).2 : Set (Set ℕ))) := by
  classical
  refine (IsWellOrder.wf : WellFounded (· < · : KunenStage → KunenStage → Prop)).induction
    (C := fun α ↦ IsLinkedIndepMod (kunenPreFilter η α) (kunenUsedLt η α)ᶜ ∧
      IsLinkedIndepMod (kunenStageState η α).1
        ((kunenUsedLt η α)ᶜ \ ((kunenStageState η α).2 : Set (Set ℕ)))) α fun α ih ↦ ?_
  have hpre : IsLinkedIndepMod (kunenPreFilter η α) (kunenUsedLt η α)ᶜ := by
    by_cases hne : Nonempty {β : KunenStage // β < α}
    · have hF_eq : kunenPreFilter η α =
          ⨅ β : {β : KunenStage // β < α}, (kunenStageState η β.1).1 :=
        inf_eq_right.mpr
          ((iInf_le _ (Classical.choice hne)).trans (kunenStageState_le_base η _))
      have hdir : Directed (· ≥ ·)
          (fun β : {β : KunenStage // β < α} ↦ (kunenStageState η β.1).1) := fun β₁ β₂ ↦
        ⟨max β₁ β₂,
          kunenStageState_antitone η (Subtype.coe_le_coe.mpr (le_max_left β₁ β₂)),
          kunenStageState_antitone η (Subtype.coe_le_coe.mpr (le_max_right β₁ β₂))⟩
      intro S hS rows hrows kOf colsOf hcols
      rw [hF_eq, Filter.mem_iInf_of_directed hdir] at hS
      obtain ⟨⟨β, hβα⟩, hSβ⟩ := hS
      have hsub_compl : (kunenUsedLt η α)ᶜ ⊆
          (kunenUsedLt η β)ᶜ \ ((kunenStageState η β).2 : Set (Set ℕ)) := fun Y hY ↦
        ⟨fun hY_lt ↦ hY <| by
          obtain ⟨⟨δ, hδβ⟩, hYδ⟩ := mem_iUnion.mp hY_lt
          exact mem_iUnion.mpr ⟨⟨δ, hδβ.trans hβα⟩, hYδ⟩,
         fun hY_step ↦ hY (mem_iUnion.mpr ⟨⟨β, hβα⟩, hY_step⟩)⟩
      exact (ih β hβα).2 S hSβ rows (hrows.trans hsub_compl) kOf colsOf hcols
    · have : IsEmpty {β : KunenStage // β < α} := not_nonempty_iff.mp hne
      have hF_eq : kunenPreFilter η α = kunenSignedFilter η := by simp [kunenPreFilter]
      have hU_eq : kunenUsedLt η α = ∅ := by simp [kunenUsedLt]
      rw [hF_eq, hU_eq, compl_empty]
      exact isLinkedIndepMod_kunenSignedFilter η
  refine ⟨hpre, ?_⟩
  rw [kunenStageState_eq]
  cases htask : kunenTaskEquiv α with
  | inl A =>
    have hex := exists_step_set hpre A
    rw [kunenSingleStep_inl hex]
    exact hex.choose_spec.choose_spec.2.2.2
  | inr p =>
    rcases p with ⟨D, γ⟩
    by_cases hD : Antitone D ∧ (∀ k, D k ∈ kunenPreFilter η α) ∧ (kunenUsedLt η α)ᶜ.Nonempty
    · rw [kunenSingleStep_inr_pos hD]
      simpa using isLinkedIndepMod_step_antitone hpre hD.2.2.choose_spec hD.1 hD.2.1
    · rw [kunenSingleStep_inr_neg hD]
      simpa using hpre

private noncomputable def kunenLimitFilter (η : Set ℕ → Bool) : Filter ℕ :=
  ⨅ α : KunenStage, (kunenStageState η α).1

private lemma kunenStage_nonempty : Nonempty KunenStage := by
  rw [← Cardinal.mk_ne_zero_iff, cardinal_mk_kunenStage]
  exact (lt_of_lt_of_le Cardinal.aleph0_pos Cardinal.aleph0_le_continuum).ne'

private lemma mem_kunenLimitFilter_iff (η : Set ℕ → Bool) {S : Set ℕ} :
    S ∈ kunenLimitFilter η ↔ ∃ α : KunenStage, S ∈ (kunenStageState η α).1 := by
  have := kunenStage_nonempty
  have hdir : Directed (· ≥ ·) (fun α : KunenStage ↦ (kunenStageState η α).1) := fun α₁ α₂ ↦
    ⟨max α₁ α₂, kunenStageState_antitone η (le_max_left α₁ α₂),
      kunenStageState_antitone η (le_max_right α₁ α₂)⟩
  exact Filter.mem_iInf_of_directed hdir S

private lemma neBot_kunenLimitFilter (η : Set ℕ → Bool) : (kunenLimitFilter η).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  obtain ⟨α, hα⟩ := (mem_kunenLimitFilter_iff η).mp (Filter.empty_mem_iff_bot.mpr hbot)
  exact (isLinkedIndepMod_kunenPreFilter_and_stage η α).2.neBot.ne (Filter.empty_mem_iff_bot.mp hα)

private lemma mem_or_compl_mem_kunenLimitFilter (η : Set ℕ → Bool) (A : Set ℕ) :
    A ∈ kunenLimitFilter η ∨ Aᶜ ∈ kunenLimitFilter η := by
  classical
  let α : KunenStage := kunenTaskEquiv.symm (Sum.inl A)
  have htask : kunenTaskEquiv α = Sum.inl A := kunenTaskEquiv.apply_symm_apply _
  have hex := exists_step_set (isLinkedIndepMod_kunenPreFilter_and_stage η α).1 A
  have hstep : (kunenStageState η α).1 = hex.choose := by
    rw [kunenStageState_eq, htask, kunenSingleStep_inl hex]
  rcases hex.choose_spec.choose_spec.2.2.1 with hA | hAc
  · exact Or.inl (Filter.mem_iInf_of_mem α (hstep ▸ hA))
  · exact Or.inr (Filter.mem_iInf_of_mem α (hstep ▸ hAc))

private lemma kunenLimitFilter_le_base (η : Set ℕ → Bool) :
    kunenLimitFilter η ≤ kunenSignedFilter η :=
  (iInf_le _ (Classical.choice kunenStage_nonempty)).trans (kunenStageState_le_base η _)

private noncomputable def kunenFamilyUltrafilter (η : Set ℕ → Bool) : Ultrafilter ℕ :=
  have := neBot_kunenLimitFilter η
  (_root_.Ultrafilter.exists_le (kunenLimitFilter η)).choose

private lemma coe_kunenFamilyUltrafilter_eq (η : Set ℕ → Bool) :
    (kunenFamilyUltrafilter η : Filter ℕ) = kunenLimitFilter η := by
  have hle : (kunenFamilyUltrafilter η : Filter ℕ) ≤ kunenLimitFilter η :=
    let _ := neBot_kunenLimitFilter η
    (_root_.Ultrafilter.exists_le (kunenLimitFilter η)).choose_spec
  refine le_antisymm hle fun A hA ↦ ?_
  rcases mem_or_compl_mem_kunenLimitFilter η A with hAlim | hAclim
  · exact hAlim
  · exact ((_root_.Ultrafilter.compl_notMem_iff.mpr hA) (hle hAclim)).elim

private lemma kunenFamilyUltrafilter_injective : Injective kunenFamilyUltrafilter := by
  intro η₁ η₂ h_eq
  funext Z
  by_contra hne
  have h₁ : (if η₁ Z then kunenBoolSet Z else (kunenBoolSet Z)ᶜ) ∈ kunenFamilyUltrafilter η₁ := by
    rw [← _root_.Ultrafilter.mem_coe, coe_kunenFamilyUltrafilter_eq]
    exact kunenLimitFilter_le_base η₁ (mem_kunenSignedFilter_bool η₁ Z)
  have h₂ : (if η₂ Z then kunenBoolSet Z else (kunenBoolSet Z)ᶜ) ∈ kunenFamilyUltrafilter η₂ := by
    rw [← _root_.Ultrafilter.mem_coe, coe_kunenFamilyUltrafilter_eq]
    exact kunenLimitFilter_le_base η₂ (mem_kunenSignedFilter_bool η₂ Z)
  rw [h_eq] at h₁
  cases hη₁ : η₁ Z <;> cases hη₂ : η₂ Z
  · exact hne (hη₁.trans hη₂.symm)
  · exact (_root_.Ultrafilter.compl_mem_iff_notMem.mp (by simpa [hη₁] using h₁))
      (by simpa [hη₂] using h₂)
  · exact (_root_.Ultrafilter.compl_mem_iff_notMem.mp (by simpa [hη₂] using h₂))
      (by simpa [hη₁] using h₁)
  · exact hne (hη₁.trans hη₂.symm)

private lemma isContinuumOK_kunenFamilyUltrafilter (η : Set ℕ → Bool) :
    (kunenFamilyUltrafilter η).IsContinuumOK := by
  classical
  rw [isContinuumOK_iff_forall_antitone]
  refine ⟨(isFree_iff _).mpr ?_, fun D hD_anti hD_mem ↦ ?_⟩
  · rw [coe_kunenFamilyUltrafilter_eq]
    exact (kunenLimitFilter_le_base η).trans (kunenSignedFilter_le_cofinite η)
  · have hex_stage : ∀ k : ℕ, ∃ β : KunenStage, D k ∈ (kunenStageState η β).1 := fun k ↦ by
      have hDk : D k ∈ kunenLimitFilter η := by
        rw [← coe_kunenFamilyUltrafilter_eq]; exact hD_mem k
      exact (mem_kunenLimitFilter_iff η).mp hDk
    choose βseq hβseq using hex_stage
    obtain ⟨β₀, hβ₀⟩ := exists_kunenStage_gt_seq βseq
    obtain ⟨α, hβ₀_lt_α, _, htask⟩ := exists_kunenStage_gt_inr D β₀
    have hD_pre : ∀ k, D k ∈ kunenPreFilter η α := fun k ↦
      (inf_le_right.trans
        (iInf_le (fun γ : {γ : KunenStage // γ < α} ↦ (kunenStageState η γ.1).1)
          ⟨βseq k, (hβ₀ k).trans hβ₀_lt_α⟩))
        (hβseq k)
    have hcond : Antitone D ∧ (∀ k, D k ∈ kunenPreFilter η α) ∧ (kunenUsedLt η α)ᶜ.Nonempty :=
      ⟨hD_anti, hD_pre, nonempty_compl_kunenUsedLt η α⟩
    let Y₀ : Set ℕ := hcond.2.2.choose
    have hstate_eq : (kunenStageState η α).1 =
        kunenPreFilter η α ⊓ finsetInterFilter (kunenOKWitness Y₀ D) := by
      rw [kunenStageState_eq, htask, kunenSingleStep_inr_pos hcond]
    refine ⟨kunenOKWitness Y₀ D, fun X ↦ ?_, fun k S hcard ↦
      finite_biInter_kunenOKWitness_sdiff Y₀ hD_anti k S hcard⟩
    rw [← _root_.Ultrafilter.mem_coe, coe_kunenFamilyUltrafilter_eq]
    exact Filter.mem_iInf_of_mem α
      (hstate_eq ▸ Filter.mem_inf_of_right (mem_finsetInterFilter_self _ X))

/-- **Kunen's $2^{\mathfrak{c}}$ $\mathfrak{c}$-OK Family Theorem**: under standard Lean axioms,
there exists an injective map $\{0, 1\}^{\mathcal{P}(\mathbb{N})} \to \beta\mathbb{N}$ whose
values are $\mathfrak{c}$-OK ultrafilters (`Ultrafilter.IsContinuumOK`) on $\mathbb{N}$. -/
theorem exists_isContinuumOK_family :
    ∃ u : (Set ℕ → Bool) → Ultrafilter ℕ,
      Function.Injective u ∧ ∀ η, (u η).IsContinuumOK :=
  ⟨kunenFamilyUltrafilter, kunenFamilyUltrafilter_injective, isContinuumOK_kunenFamilyUltrafilter⟩

/-- **Kunen's $2^{\mathfrak{c}}$ Weak $P$-Point Family Theorem**: under standard Lean axioms, there
exists an injective map $\{0, 1\}^{\mathcal{P}(\mathbb{N})} \to \beta\mathbb{N}$ whose values are
weak $P$-points (`Ultrafilter.IsWeakPPoint`) on $\mathbb{N}$. -/
theorem exists_isWeakPPoint_family :
    ∃ u : (Set ℕ → Bool) → Ultrafilter ℕ,
      Function.Injective u ∧ ∀ η, (u η).IsWeakPPoint := by
  obtain ⟨u, hu_inj, hu_ok⟩ := exists_isContinuumOK_family
  exact ⟨u, hu_inj, fun η ↦ (hu_ok η).isWeakPPoint⟩

end KunenTransfiniteFamily

section KunenRudinKeislerInequivalentFamily

private lemma card_isWeakPPoint_nat :
    #{v : Ultrafilter ℕ // v.IsWeakPPoint} = (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) := by
  let W : Type := {v : Ultrafilter ℕ // v.IsWeakPPoint}
  apply le_antisymm
  · have hinj : Injective (fun v : W ↦ (v.1 : Filter ℕ).sets) := fun v₁ v₂ h ↦
      Subtype.ext (_root_.Ultrafilter.coe_injective (Filter.sets_injective h))
    refine (Cardinal.mk_le_of_injective hinj).trans_eq ?_
    rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  · obtain ⟨u₀, hu₀_inj, hu₀_wp⟩ := exists_isWeakPPoint_family
    have hinj : Injective (fun η : Set ℕ → Bool ↦ (⟨u₀ η, hu₀_wp η⟩ : W)) :=
      fun _ _ h ↦ hu₀_inj (congrArg Subtype.val h)
    have hdom : #(Set ℕ → Bool) = (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) := by
      rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_set, Cardinal.mk_nat,
        Cardinal.two_power_aleph0, Cardinal.lift_id, Cardinal.lift_id]
    exact hdom ▸ Cardinal.mk_le_of_injective hinj

private lemma card_perm_nat_le_continuum : #(Equiv.Perm ℕ) ≤ 𝔠 := by
  have hinj_fn : Injective (fun σ : Equiv.Perm ℕ ↦ (σ : ℕ → ℕ)) :=
    fun _ _ h ↦ Equiv.ext (congrFun h)
  refine (Cardinal.mk_le_of_injective hinj_fn).trans ?_
  rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id]
  calc (ℵ₀ : Cardinal.{0}) ^ ℵ₀
      ≤ ((2 : Cardinal.{0}) ^ ℵ₀) ^ ℵ₀ :=
        Cardinal.power_le_power_right (Cardinal.cantor ℵ₀).le
    _ = 𝔠 := by rw [Cardinal.two_power_aleph0, Cardinal.continuum_power_aleph0]

/-- **Kunen's $2^{2^{\aleph_0}}$ Pairwise Rudin–Keisler Inequivalent Weak $P$-Points**: under
standard Lean axioms, there exist an index type $I$ of cardinality $2^{2^{\aleph_0}}$ and a family
$u : I \to \mathrm{Ultrafilter}\;\mathbb{N}$ of weak $P$-points on $\mathbb{N}$ whose members are
pairwise Rudin–Keisler inequivalent (`Ultrafilter.RudinKeislerEquiv`). -/
theorem exists_pairwise_not_rudinKeislerEquiv_isWeakPPoint :
    ∃ (I : Type) (u : I → Ultrafilter ℕ),
      #I = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀) ∧
      (∀ i, (u i).IsWeakPPoint) ∧
      Pairwise (fun i j ↦ ¬ (u i).RudinKeislerEquiv (u j)) := by
  classical
  -- Step 1: Form the quotient of weak P-points on `ℕ` modulo Rudin–Keisler equivalence.
  let W : Type := {v : Ultrafilter ℕ // v.IsWeakPPoint}
  have hcard_W : #W = (2 : Cardinal.{0}) ^ (𝔠 : Cardinal.{0}) := card_isWeakPPoint_nat
  let rkSetoid : Setoid W :=
    { r := fun x y ↦ x.1.RudinKeislerEquiv y.1
      iseqv := ⟨fun x ↦ rudinKeislerEquiv_refl x.1, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }
  let Q : Type := Quotient rkSetoid
  -- Step 2: Inject `W` into `Q × Equiv.Perm ℕ` to bound `#W ≤ #Q * 𝔠`.
  have hex_perm : ∀ x : W, ∃ σ : Equiv.Perm ℕ,
      _root_.Ultrafilter.map σ (Quotient.out (s := rkSetoid) ⟦x⟧).1 = x.1 := fun x ↦ by
    have heq : (Quotient.out (s := rkSetoid) ⟦x⟧).1.RudinKeislerEquiv x.1 :=
      Quotient.exact (Quotient.out_eq ⟦x⟧)
    exact rudinKeislerEquiv_nat_iff_exists_equiv.mp heq.symm
  choose σOf hσOf using hex_perm
  have hinj_prod : Injective (fun x : W ↦ ((⟦x⟧ : Q), σOf x)) := fun x₁ x₂ h ↦ by
    obtain ⟨hq, hσ⟩ := Prod.mk.inj h
    apply Subtype.ext
    rw [← hσOf x₁, ← hσOf x₂, hq, hσ]
  have hW_le_mul : #W ≤ #Q * 𝔠 := by
    refine (Cardinal.mk_le_of_injective hinj_prod).trans ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
    exact mul_le_mul' le_rfl card_perm_nat_le_continuum
  -- Step 3: Deduce `𝔠 < #Q` and `#Q = 2 ^ 2 ^ ℵ₀` by cardinal arithmetic.
  have hcont_lt_Q : 𝔠 < #Q := by
    by_contra! hQ_le
    have hmul_le : #Q * 𝔠 ≤ 𝔠 :=
      (mul_le_mul' hQ_le le_rfl).trans_eq (Cardinal.mul_eq_self Cardinal.aleph0_le_continuum)
    have hW_le : #W ≤ 𝔠 := hW_le_mul.trans hmul_le
    rw [hcard_W] at hW_le
    exact not_lt_of_ge hW_le (Cardinal.cantor 𝔠)
  have hcard_Q : #Q = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀) := by
    rw [Cardinal.two_power_aleph0]
    apply le_antisymm
    · exact (Cardinal.mk_le_of_injective (Quotient.out_injective (s := rkSetoid))).trans_eq
        hcard_W
    · have hinf_Q : ℵ₀ ≤ #Q := Cardinal.aleph0_le_continuum.trans hcont_lt_Q.le
      have hmul_eq : #Q * 𝔠 = #Q := by
        rw [Cardinal.mul_eq_max hinf_Q Cardinal.aleph0_le_continuum, max_eq_left hcont_lt_Q.le]
      rw [← hcard_W, ← hmul_eq]
      exact hW_le_mul
  -- Step 4: Choose one representative per equivalence class via `Quotient.out`.
  refine ⟨Q, fun q ↦ (Quotient.out (s := rkSetoid) q).1, hcard_Q,
    fun q ↦ (Quotient.out (s := rkSetoid) q).2, fun q₁ q₂ hne hrk ↦ hne ?_⟩
  have hmk : (⟦Quotient.out (s := rkSetoid) q₁⟧ : Q) = ⟦Quotient.out (s := rkSetoid) q₂⟧ :=
    Quotient.sound hrk
  simpa only [Quotient.out_eq] using hmk

end KunenRudinKeislerInequivalentFamily

end PaperLib.Ultrafilter
