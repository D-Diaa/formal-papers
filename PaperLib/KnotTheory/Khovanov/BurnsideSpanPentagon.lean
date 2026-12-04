module

public import PaperLib.KnotTheory.Khovanov.BurnsideCoherence

/-!
# Cocycle Pentagon for Canonical Strict-Inclusion Burnside Spans

This module proves the cocycle pentagon `BurnsideCubeFunctor.compSpanIso_assoc` for the canonical
bubble-sorted span composition `2`-isomorphisms `BurnsideCubeFunctor.compSpanIso` on strict
inclusions `S ⊂ M ⊂ L ⊂ T` in `{0, 1}^n` under `3`-cube hexagon coherence, working under standard
Lean axioms.

## Main definitions

- `PaperLib.KhovanovHomotopy.constBoolCubeFunctor`: constant `Bool`-valued Burnside cube functor
  on `CubePoset n` for non-vacuity and coherence witnesses.

## Main results

- `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.compSpanIso_assoc`: cocycle pentagon for
  `BurnsideCubeFunctor.compSpanIso` under `F.IsThreeCubeCoherent`.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Finset

namespace PaperLib.KhovanovHomotopy

private abbrev BCF (n : ℕ) := BurnsideCubeFunctor n

private abbrev FS (n : ℕ) := Finset (Fin n)

private abbrev LFin (n : ℕ) := List (Fin n)

private abbrev Obj {n : ℕ} (F : BCF n) (S : FS n) : BurnsideTwoCat := F.obj (OrderDual.toDual S)

private lemma ec {n : ℕ} {S : FS n} {a : Fin n} (h : a ∈ S) : S.erase a ⋖ S :=
  erase_covBy_of_mem h

private lemma wlEq {C : Type*} [Bicategory C] {a b c : C} {f : a ⟶ b} {g₁ g₂ : b ⟶ c}
    (h : g₁ = g₂) : f ◁ eqToHom h = eqToHom (congrArg (f ≫ ·) h) := by cases h; simp

private lemma eqToHom_wr {C : Type*} [Bicategory C] {a b c : C} {P Q : a ⟶ b} (h : P = Q)
    (R : b ⟶ c) : eqToHom (congrArg (· ≫ R) h) = eqToHom h ▷ R := by subst h; simp

private lemma eqToHom_wl_comm {C : Type*} [Bicategory C] {a b c : C} {f₁ f₂ : a ⟶ b} (hf : f₁ = f₂)
    {g₁ g₂ : b ⟶ c} (α : g₁ ⟶ g₂) : eqToHom (congrArg (· ≫ g₁) hf) ≫ f₂ ◁ α =
      f₁ ◁ α ≫ eqToHom (congrArg (· ≫ g₂) hf) := by subst hf; simp

private lemma sdiff_erase_comm {n : ℕ} {S T : FS n} {a : Fin n} (_haS : a ∉ S) :
    (T.erase a) \ S = (T \ S).erase a := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto

private lemma card_sdiff_erase_mem {n : ℕ} {S T : FS n} {a : Fin n} (ha : a ∈ T \ S) :
    #((T.erase a) \ S) = #(T \ S) - 1 := by
  rw [sdiff_erase_comm (Finset.mem_sdiff.mp ha).2, Finset.card_erase_of_mem ha]

private lemma card_sdiff_one_props {n : ℕ} {S T : FS n} {a : Fin n} (hST : S ⊂ T)
    (ha : a ∈ T \ S) (hd : #(T \ S) = 1) :
    T \ S = {a} ∧ T.erase a = S ∧ (T \ S).sort (· ≤ ·) = [a] ∧ S ⋖ T := by
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hd
  have hdiff : T \ S = {a} := (Finset.mem_singleton.mp (hx ▸ ha)) ▸ hx
  have hTa : T.erase a = S := by
    ext y; simp only [Finset.mem_erase]
    refine ⟨fun ⟨hne, hyT⟩ ↦ by_contra fun hyS ↦ hne (Finset.mem_singleton.mp
      (hdiff ▸ Finset.mem_sdiff.mpr ⟨hyT, hyS⟩)), fun hyS ↦
      ⟨fun hya ↦ (Finset.mem_sdiff.mp ha).2 (hya ▸ hyS), hST.subset hyS⟩⟩
  exact ⟨hdiff, hTa, by rw [hdiff]; exact Finset.sort_singleton (· ≤ ·) a,
    hTa ▸ ec (Finset.mem_sdiff.mp ha).1⟩

private lemma ssubset_erase_mem {n : ℕ} {S T : FS n} {a : Fin n} (h : S ⊂ T) (ha : a ∈ T \ S)
    (hcard : 2 ≤ #(T \ S)) : S ⊂ T.erase a := by
  have haS := (Finset.mem_sdiff.mp ha).2
  have hne : ((T.erase a) \ S).Nonempty := by
    rw [sdiff_erase_comm haS, ← Finset.card_pos, Finset.card_erase_of_mem ha]; omega
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_erase.mpr ⟨h.subset, haS⟩, fun heq ↦ by
    simp [heq] at hne⟩

private lemma sort_eq_cons_min' {n : ℕ} {A : FS n} (hne : A.Nonempty) :
    A.sort (· ≤ ·) = A.min' hne :: (A.erase (A.min' hne)).sort (· ≤ ·) := by
  set a := A.min' hne
  have hnd : (a :: (A.erase a).sort (· ≤ ·)).Nodup :=
    List.nodup_cons.mpr ⟨by simp, (A.erase a).sort_nodup _⟩
  have hpw : (a :: (A.erase a).sort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_cons.mpr
    ⟨fun x hx ↦ Finset.min'_le A x (Finset.mem_of_mem_erase ((Finset.mem_sort _).mp hx)),
      (A.erase a).pairwise_sort _⟩
  have hto : (a :: (A.erase a).sort (· ≤ ·)).toFinset = A := by
    ext x; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, Finset.mem_sort,
      Finset.mem_erase]
    exact ⟨fun h ↦ h.elim (· ▸ Finset.min'_mem A hne) And.right,
      fun hx ↦ by by_cases hxa : x = a <;> simp [hxa, hx]⟩
  exact (congrArg (·.sort (· ≤ ·)) hto).symm.trans ((List.toFinset_sort (· ≤ ·) hnd).mpr hpw)

private lemma pcConsSort {n : ℕ} {S T : FS n} {a : Fin n} (ha : a ∈ T) (hS : S ⊂ T.erase a) :
    CubePathCond T S (a :: ((T.erase a) \ S).sort (· ≤ ·)) :=
  ⟨List.nodup_cons.mpr ⟨by simp, ((T.erase a) \ S).sort_nodup _⟩,
    fun _ hc ↦ (List.mem_cons.mp hc).elim (· ▸ ha) fun hc' ↦
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hc')).1).2,
    by rw [← sdiff_erase_eq, show (((T.erase a) \ S).sort (· ≤ ·)).toFinset = (T.erase a) \ S by
      ext x; simp, Finset.sdiff_sdiff_eq_self hS.le]⟩

private lemma edgeCompNil {n : ℕ} (F : BCF n) {T M S : FS n} (hMS : M = S) (h₁ : M ⋖ T)
    (h₂ : S ⋖ T) (hP : CubePathCond M S []) :
    F.edgeSpan h₁ ≫ pathSpanAt F [] hP = F.edgeSpan h₂ ≫ 𝟙 (Obj F S) := by
  subst hMS; rw [pathSpanAt_nil]

private def spanToCubeAux {n : ℕ} (F : BCF n) : (d : ℕ) → ∀ {S T : FS n} (hST : S ⊂ T)
    (_ : #(T \ S) = d),
      F.spanOfStrict hST ≅ pathSpanAt F ((T \ S).sort (· ≤ ·)) (CubePathCond.cube hST.le)
  | 0, _, _, hST, hd =>
    absurd hd (Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr hST.not_subset))
  | 1, S, T, hST, hd => by
    have hne := Finset.sdiff_nonempty.mpr hST.not_subset; let a := (T \ S).min' hne
    have ha := Finset.min'_mem _ hne; obtain ⟨_, hTa, hs, hcov⟩ := card_sdiff_one_props hST ha hd
    have hP : CubePathCond T S [a] := hs ▸ CubePathCond.cube hST.le
    exact eqToIso (F.spanOfStrict_covBy hcov) ≪≫ (ρ_ (F.edgeSpan hcov)).symm ≪≫
      eqToIso (edgeCompNil F hTa (ec (Finset.mem_sdiff.mp ha).1) hcov hP.tail).symm ≪≫
      eqToIso (pathSpanAt_cons hP).symm ≪≫ eqToIso (pathSpanAt_congr hs.symm hP
        (CubePathCond.cube hST.le))
  | d + 2, S, T, hST, hd => by
    have hne := Finset.sdiff_nonempty.mpr hST.not_subset; let a := (T \ S).min' hne
    have ha := Finset.min'_mem _ hne; have haT := (Finset.mem_sdiff.mp ha).1
    have hSa := ssubset_erase_mem hST ha (by omega)
    have hsort : (T \ S).sort (· ≤ ·) = a :: ((T.erase a) \ S).sort (· ≤ ·) := by
      rw [sort_eq_cons_min' hne, sdiff_erase_comm (Finset.mem_sdiff.mp ha).2]
    have hP : CubePathCond T S (a :: ((T.erase a) \ S).sort (· ≤ ·)) :=
      hsort ▸ CubePathCond.cube hST.le
    exact eqToIso (F.spanOfStrict_eq_cons_of_min' hST (by omega) rfl haT hSa) ≪≫
      whiskerLeftIso (F.edgeSpan (ec haT))
        (spanToCubeAux F (d + 1) hSa (by rw [card_sdiff_erase_mem ha, hd]; rfl)) ≪≫
      eqToIso ((pathSpanAt_cons hP).symm.trans
        (pathSpanAt_congr hsort.symm hP (CubePathCond.cube hST.le)))

private def spanToCube {n : ℕ} (F : BCF n) {S T : FS n} (hST : S ⊂ T) :
    F.spanOfStrict hST ≅ pathSpanAt F ((T \ S).sort (· ≤ ·)) (CubePathCond.cube hST.le) :=
  spanToCubeAux F #(T \ S) hST rfl

private lemma spanToCubeAux_eq {n : ℕ} (F : BCF n) {d : ℕ} {S T : FS n} (hST : S ⊂ T)
    (hd : #(T \ S) = d) : spanToCubeAux F d hST hd = spanToCube F hST := by subst hd; rfl

private lemma spanToCube_one {n : ℕ} (F : BCF n) {S T : FS n} {a : Fin n} (hST : S ⊂ T)
    (ha : a ∈ T \ S) (hd : #(T \ S) = 1) (hcov : S ⋖ T) (hTa : T.erase a = S)
    (hs : (T \ S).sort (· ≤ ·) = [a]) (hP : CubePathCond T S [a]) :
    spanToCube F hST = eqToIso (F.spanOfStrict_covBy hcov) ≪≫ (ρ_ (F.edgeSpan hcov)).symm ≪≫
      eqToIso (edgeCompNil F hTa (ec (Finset.mem_sdiff.mp ha).1) hcov hP.tail).symm ≪≫
      eqToIso (pathSpanAt_cons hP).symm ≪≫
      eqToIso (pathSpanAt_congr hs.symm hP (CubePathCond.cube hST.le)) := by
  have hne := Finset.sdiff_nonempty.mpr hST.not_subset
  have hmin : (T \ S).min' hne = a :=
    Finset.mem_singleton.mp ((card_sdiff_one_props hST ha hd).1 ▸ Finset.min'_mem _ hne)
  subst hmin; rw [← spanToCubeAux_eq F hST hd]; rfl

private lemma spanToCube_cons {n : ℕ} (F : BCF n) {S T : FS n} (hST : S ⊂ T)
    (hcard : 2 ≤ #(T \ S)) {b : Fin n}
    (hb : b = (T \ S).min' (Finset.sdiff_nonempty.mpr hST.not_subset)) (hbT : b ∈ T)
    (hSb : S ⊂ T.erase b) (hsplit : F.spanOfStrict hST = F.edgeSpan (ec hbT) ≫ F.spanOfStrict hSb)
    (hRHS : F.edgeSpan (ec hbT) ≫
        pathSpanAt F (((T.erase b) \ S).sort (· ≤ ·)) (CubePathCond.cube hSb.le) =
      pathSpanAt F ((T \ S).sort (· ≤ ·)) (CubePathCond.cube hST.le)) :
    spanToCube F hST = eqToIso hsplit ≪≫ whiskerLeftIso (F.edgeSpan (ec hbT)) (spanToCube F hSb) ≪≫
      eqToIso hRHS := by
  obtain ⟨d, hd⟩ : ∃ d, #(T \ S) = d + 2 := ⟨#(T \ S) - 2, by omega⟩
  rw [← spanToCubeAux_eq F hST hd]; subst hb; dsimp only [spanToCubeAux]; rw [spanToCubeAux_eq]

private lemma whiskerLeft_rho_face {C : Type*} [Bicategory C] {a b c e : C}
    {f₁ : a ⟶ b} {g₁ : b ⟶ e} {f₂ : a ⟶ c} {g₂ : c ⟶ e} (φ : f₁ ≫ g₁ ⟶ f₂ ≫ g₂) :
    f₁ ◁ (ρ_ g₁).hom ≫ φ ≫ f₂ ◁ (ρ_ g₂).inv =
      (α_ f₁ g₁ (𝟙 e)).inv ≫ φ ▷ (𝟙 e) ≫ (α_ f₂ g₂ (𝟙 e)).hom := by
  have h1 : f₁ ◁ (ρ_ g₁).hom = (α_ f₁ g₁ (𝟙 e)).inv ≫ (ρ_ (f₁ ≫ g₁)).hom := by
    rw [rightUnitor_comp, Iso.inv_hom_id_assoc]
  have h2 : f₂ ◁ (ρ_ g₂).inv = (ρ_ (f₂ ≫ g₂)).inv ≫ (α_ f₂ g₂ (𝟙 e)).hom := by
    rw [← cancel_mono (f₂ ◁ (ρ_ g₂).hom), ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.assoc, ← rightUnitor_comp, Iso.inv_hom_id]
  have hn : (ρ_ (f₁ ≫ g₁)).hom ≫ φ = φ ▷ 𝟙 e ≫ (ρ_ (f₂ ≫ g₂)).hom := (rightUnitor_naturality φ).symm
  rw [h1, h2, Category.assoc, reassoc_of% hn, Iso.hom_inv_id_assoc]

private lemma spanToCube_heq_inv {n : ℕ} (F : BCF n) {S M₁ M₂ : FS n} (hM : M₁ = M₂)
    (hS₁ : S ⊂ M₁) (hS₂ : S ⊂ M₂) {T : FS n} (h₁ : M₁ ⋖ T) (h₂ : M₂ ⋖ T) :
    F.edgeSpan h₁ ◁ (spanToCube F hS₁).inv = eqToHom (by subst hM; rfl) ≫
      F.edgeSpan h₂ ◁ (spanToCube F hS₂).inv ≫ eqToHom (by subst hM; rfl) := by subst hM; simp

private lemma edgeSpan_comp_spanOfStrict_congr {n : ℕ} (F : BCF n) {S M₁ M₂ T : FS n}
    (hM : M₁ = M₂) (h₁ : M₁ ⋖ T) (h₂ : M₂ ⋖ T) (hS₁ : S ⊂ M₁) (hS₂ : S ⊂ M₂) :
    F.edgeSpan h₁ ≫ F.spanOfStrict hS₁ = F.edgeSpan h₂ ≫ F.spanOfStrict hS₂ := by
  subst hM; rfl

private lemma consSpanIso_swIso {n : ℕ} (F : BCF n) :
    ∀ (d : ℕ) {S T : FS n} {a : Fin n} (ha : a ∈ T) (hS : S ⊂ T.erase a) (_ : #(T \ S) = d)
      (hc : CubePathCond T S (a :: ((T.erase a) \ S).sort (· ≤ ·))),
      SwapReachable F hc (CubePathCond.cube (hS.trans (Finset.erase_ssubset ha)).le)
        (eqToHom (pathSpanAt_cons hc) ≫ F.edgeSpan (ec ha) ◁ (spanToCube F hS).inv ≫
          (F.consSpanIso ha hS).hom ≫
          (spanToCube F (hS.trans (Finset.erase_ssubset ha))).hom)
  | 0, _, _, _, ha, hS, hd, _ =>
    absurd hd (Finset.card_ne_zero.mpr
      (Finset.sdiff_nonempty.mpr (hS.trans (Finset.erase_ssubset ha)).not_subset))
  | 1, S, T, a, ha, hS, _hd, _ => by
    exfalso; have haS : a ∉ S := fun h ↦ (Finset.notMem_erase a T) (hS.subset h)
    have h1 := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hS.not_subset)
    have h2 := card_sdiff_erase_mem (Finset.mem_sdiff.mpr ⟨ha, haS⟩); omega
  | d + 2, S, T, a, ha, hS, hd, hc => by
    have hST := hS.trans (Finset.erase_ssubset ha)
    have hne := Finset.sdiff_nonempty.mpr hST.not_subset; let b := (T \ S).min' hne
    have hb := Finset.min'_mem _ hne; have hbT := (Finset.mem_sdiff.mp hb).1
    have haS : a ∉ S := fun h ↦ (Finset.notMem_erase a T) (hS.subset h)
    have ha_sdiff := Finset.mem_sdiff.mpr ⟨ha, haS⟩
    have hSb := ssubset_erase_mem hST hb (by omega)
    have hRHS := F.spanOfStrict_eq_cons_of_min' hST (by omega) rfl hbT hSb
    have hsort : (T \ S).sort (· ≤ ·) = b :: ((T.erase b) \ S).sort (· ≤ ·) := by
      rw [sort_eq_cons_min' hne, sdiff_erase_comm (Finset.mem_sdiff.mp hb).2]
    have hPb : CubePathCond T S (b :: ((T.erase b) \ S).sort (· ≤ ·)) :=
      hsort ▸ CubePathCond.cube hST.le
    have hST_eq := spanToCube_cons F hST (by omega) rfl hbT hSb hRHS
      ((pathSpanAt_cons (F := F) hPb).symm.trans
        (pathSpanAt_congr hsort.symm hPb (CubePathCond.cube hST.le)))
    by_cases hab : a = b
    · have hab' : a = (T \ S).min' hne := hab; subst hab'
      rw [F.consSpanIso_of_eq_min' ha hS rfl hRHS, hST_eq]
      simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (F.edgeSpan (ec ha) ◁ _), ← whiskerLeft_comp, Iso.inv_hom_id,
        whiskerLeft_id, Category.id_comp, eqToHom_trans]
      exact SwapReachable.congr hsort.symm hc (CubePathCond.cube hST.le)
    · have hb_in_Ta := Finset.mem_erase.mpr ⟨Ne.symm hab, hbT⟩
      have ha_in_Tb := Finset.mem_erase.mpr ⟨hab, ha⟩
      have hcard_Ta : #((T.erase a) \ S) = d + 1 := by rw [card_sdiff_erase_mem ha_sdiff, hd]; rfl
      have hcard_Tb : #((T.erase b) \ S) = d + 1 := by rw [card_sdiff_erase_mem hb, hd]; rfl
      cases d with
      | zero =>
        have hb_Ta := Finset.mem_sdiff.mpr ⟨hb_in_Ta, (Finset.mem_sdiff.mp hb).2⟩
        have ha_Tb := Finset.mem_sdiff.mpr ⟨ha_in_Tb, haS⟩
        obtain ⟨_, hSa_er, hSa_s, hcov_a⟩ := card_sdiff_one_props hS hb_Ta hcard_Ta
        obtain ⟨_, hSb_er, hSb_s, hcov_b⟩ := card_sdiff_one_props hSb ha_Tb hcard_Tb
        rw [F.consSpanIso_of_card_two ha hS hd rfl hab hbT hSb hcov_a hcov_b hRHS, hST_eq,
          spanToCube_one F hS hb_Ta hcard_Ta hcov_a hSa_er hSa_s
            (hSa_s ▸ CubePathCond.cube hS.le),
          spanToCube_one F hSb ha_Tb hcard_Tb hcov_b hSb_er hSb_s
            (hSb_s ▸ CubePathCond.cube hSb.le)]
        simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, Iso.symm_hom,
          Iso.symm_inv, whiskerLeftIso_hom, whiskerLeft_comp, wlEq, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
        rw [reassoc_of% (whiskerLeft_rho_face (F.faceIso hcov_a (ec ha) hcov_b (ec hbT)).hom)]
        have hLab : a :: ((T.erase a) \ S).sort (· ≤ ·) = [a, b] := by rw [hSa_s]
        have hLba : (T \ S).sort (· ≤ ·) = [b, a] := by rw [hsort, hSb_s]
        have hPab : CubePathCond T S [a, b] := hLab ▸ hc
        have hPnil : CubePathCond S S [] :=
          ⟨List.nodup_nil, fun _ h ↦ absurd h List.not_mem_nil, by simp⟩
        have hsw : SwapReachable F hc (CubePathCond.cube hST.le) _ :=
          SwapReachable.trans (SwapReachable.congr hLab hc hPab)
            (SwapReachable.trans (SwapReachable.step 0 hPab)
              (SwapReachable.congr ((swapAdj_zero_cons a b []).trans hLba.symm) (hPab.swap 0) _))
        rw [swapAdjSpanIso_zero_hom F hPab hSa_er.symm hcov_a (ec ha) hcov_b (ec hbT) hPnil] at hsw
        have htw := twoStepFaceIso_congr_right F hcov_a (ec ha) hcov_b (ec hbT)
          (pathSpanAt_nil (F := F) hPnil)
        rw [reassoc_of% htw, twoStepFaceIso_hom] at hsw
        simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] using hsw
      | succ d' =>
        have hne_Ta := Finset.sdiff_nonempty.mpr hS.not_subset
        have hmin_Ta : b = ((T.erase a) \ S).min' hne_Ta := by
          have heq : (T.erase a) \ S = (T \ S).erase a := sdiff_erase_comm haS
          have hne' : ((T \ S).erase a).Nonempty := heq ▸ hne_Ta
          have hmin1 : ((T \ S).erase a).min' hne' = b := le_antisymm
            (Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩))
            (Finset.min'_le _ _ (Finset.mem_of_mem_erase (Finset.min'_mem _ hne')))
          exact (by convert hmin1 using 1; congr 1 : ((T.erase a) \ S).min' hne_Ta = b).symm
        have hSab := ssubset_erase_mem hS
          (Finset.mem_sdiff.mpr ⟨hb_in_Ta, (Finset.mem_sdiff.mp hb).2⟩) (by omega)
        have hComm : (T.erase a).erase b = (T.erase b).erase a := Finset.erase_right_comm
        have hSab' : S ⊂ (T.erase b).erase a := hComm ▸ hSab
        have hcov1 : (T.erase b).erase a ⋖ T.erase a := hComm ▸ ec hb_in_Ta
        have hcov2 : (T.erase b).erase a ⋖ T.erase b := ec ha_in_Tb
        have hLHS := F.spanOfStrict_eq_cons_of_min' hS (by omega) hmin_Ta hb_in_Ta hSab
        have hMid' := edgeSpan_comp_spanOfStrict_congr F hComm (ec hb_in_Ta) hcov1 hSab hSab'
        have hsort_Ta : ((T.erase a) \ S).sort (· ≤ ·) =
            b :: (((T.erase a).erase b) \ S).sort (· ≤ ·) := by
          rw [sort_eq_cons_min' hne_Ta, ← hmin_Ta, sdiff_erase_comm (Finset.mem_sdiff.mp hb).2]
        have hPa : CubePathCond (T.erase a) S (b :: (((T.erase a).erase b) \ S).sort (· ≤ ·)) :=
          hsort_Ta ▸ CubePathCond.cube hS.le
        have hS_eq := spanToCube_cons F hS (by omega) hmin_Ta hb_in_Ta hSab hLHS
          ((pathSpanAt_cons (F := F) hPa).symm.trans
            (pathSpanAt_congr hsort_Ta.symm hPa (CubePathCond.cube hS.le)))
        have hL0 : (((T.erase a).erase b) \ S).sort (· ≤ ·) =
            (((T.erase b).erase a) \ S).sort (· ≤ ·) := by rw [hComm]
        have hPab : CubePathCond T S (a :: b :: (((T.erase b).erase a) \ S).sort (· ≤ ·)) :=
          (by rw [hsort_Ta, hL0] : a :: ((T.erase a) \ S).sort (· ≤ ·) = _) ▸ hc
        have hPba : CubePathCond T S (b :: a :: (((T.erase b).erase a) \ S).sort (· ≤ ·)) :=
          hPab.swap 0
        have hComb := SwapReachable.trans
          (SwapReachable.trans (SwapReachable.congr (by rw [hsort_Ta, hL0]) hc hPab)
            (SwapReachable.trans (SwapReachable.step 0 hPab)
              (SwapReachable.congr (swapAdj_zero_cons a b _) (hPab.swap 0) hPba)))
          (SwapReachable.trans (SwapReachable.whiskerLeft_edge F b (ec hbT) hPba hPb
            (consSpanIso_swIso F (d' + 2) ha_in_Tb hSab' hcard_Tb (pcConsSort ha_in_Tb hSab')))
            (SwapReachable.congr hsort.symm hPb (CubePathCond.cube hST.le)))
        rw [swapAdjSpanIso_zero_hom F hPab hComm.symm hcov1 (ec ha) hcov2 (ec hbT)
          (CubePathCond.cube hSab'.le)] at hComb
        rw [F.consSpanIso_of_card_ge_three ha hS (by omega) rfl hab hbT hSb hb_in_Ta ha_in_Tb
          hSab hSab' hcov1 hcov2 hLHS hMid' hRHS, hST_eq, hS_eq]
        simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv,
          Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
          whiskerLeft_comp, wlEq, Category.assoc, eqToHom_trans_assoc]
        rw [spanToCube_heq_inv F hComm hSab hSab' (ec hb_in_Ta) hcov1]
        simp only [whiskerLeft_comp, wlEq, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [reassoc_of% (twoStepFaceIso_hom F hcov1 (ec ha) hcov2 (ec hbT)
            (F.spanOfStrict hSab')).symm,
          ← Category.assoc (F.edgeSpan (ec ha) ◁ _),
          ← twoStepFaceIso_nat F hcov1 (ec ha) hcov2 (ec hbT) (spanToCube F hSab').inv]
        simp only [whiskerLeft_comp, wlEq, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
          eqToHom_refl, Category.id_comp] at hComb ⊢
        exact hComb

private lemma compSpanIso_one_app {n : ℕ} (F : BCF n) {S M T : FS n} {a : Fin n} (ha : a ∈ T \ M)
    (hSM : S ⊂ M) (hMT : M ⊂ T) (hd : #(T \ M) = 1) (hTa : T.erase a = M)
    (hs : (T \ M).sort (· ≤ ·) = [a]) (hcov : M ⋖ T)
    (h₁₂ : CubePathCond T S ((T \ M).sort (· ≤ ·) ++ (M \ S).sort (· ≤ ·)))
    (h12' : CubePathCond T S (a :: ((T.erase a) \ S).sort (· ≤ ·))) :
    (pathAppendIso F ((T \ M).sort (· ≤ ·)) ((M \ S).sort (· ≤ ·))
        (CubePathCond.cube hMT.le) (CubePathCond.cube hSM.le) h₁₂).inv ≫
      (spanToCube F hMT).inv ▷ pathSpanAt F ((M \ S).sort (· ≤ ·)) (CubePathCond.cube hSM.le) ≫
      F.spanOfStrict hMT ◁ (spanToCube F hSM).inv =
      eqToHom (pathSpanAt_congr (by rw [hs, ← hTa]; rfl) h₁₂ h12') ≫
      eqToHom (pathSpanAt_cons h12') ≫
      F.edgeSpan (ec (Finset.mem_sdiff.mp ha).1) ◁ (spanToCube F (hTa.symm ▸ hSM)).inv ≫
      eqToHom (by subst hTa; rw [F.spanOfStrict_covBy hcov]) := by
  subst hTa; have hP1 : CubePathCond T (T.erase a) [a] := hs ▸ CubePathCond.cube hMT.le
  have haT := (Finset.mem_sdiff.mp ha).1
  rw [pathAppendIso_inv_congr_left F hs (CubePathCond.cube hMT.le) hP1 (CubePathCond.cube hSM.le)
      h₁₂ h12',
    Category.assoc, Category.assoc, spanToCube_one F hMT ha hd hcov rfl hs hP1]
  simp only [Iso.trans_inv, eqToIso.inv, Iso.symm_inv, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (by simp only [← comp_whiskerRight, eqToHom_trans_assoc] :
    eqToHom (pathSpanAt_congr hs.symm hP1 (CubePathCond.cube hMT.le)) ▷ _ ≫
      eqToHom (pathSpanAt_congr hs (CubePathCond.cube hMT.le) hP1) ▷ _ ≫
      eqToHom (pathSpanAt_cons hP1) ▷ _ ≫
      eqToHom (edgeCompNil F rfl (ec haT) hcov hP1.tail) ▷ _ ≫
      (ρ_ (F.edgeSpan hcov)).hom ▷ _ =
    (eqToHom (by rw [pathSpanAt_cons hP1, pathSpanAt_nil hP1.tail]) ≫
      (ρ_ (F.edgeSpan (ec haT))).hom) ▷ _),
    reassoc_of% (pathAppendIso_inv_singleton_rho F haT hP1 (CubePathCond.cube hSM.le) h12'),
    ← eqToHom_wr, eqToHom_wl_comm (F.spanOfStrict_covBy hcov).symm (spanToCube F hSM).inv]

private lemma compSpanIso_swIso {n : ℕ} (F : BCF n) :
    ∀ (d : ℕ) {S M T : FS n} (hSM : S ⊂ M) (hMT : M ⊂ T) (_ : #(T \ M) = d)
      (h₁₂ : CubePathCond T S ((T \ M).sort (· ≤ ·) ++ (M \ S).sort (· ≤ ·))),
      SwapReachable F h₁₂ (CubePathCond.cube (hSM.trans hMT).le)
        ((pathAppendIso F ((T \ M).sort (· ≤ ·)) ((M \ S).sort (· ≤ ·))
            (CubePathCond.cube hMT.le) (CubePathCond.cube hSM.le) h₁₂).inv ≫
          (spanToCube F hMT).inv ▷ pathSpanAt F ((M \ S).sort (· ≤ ·)) (CubePathCond.cube hSM.le) ≫
          F.spanOfStrict hMT ◁ (spanToCube F hSM).inv ≫ (F.compSpanIso hSM hMT).hom ≫
          (spanToCube F (hSM.trans hMT)).hom)
  | 0, _, _, _, _, hMT, hd, _ =>
    absurd hd (Finset.card_ne_zero.mpr (Finset.sdiff_nonempty.mpr hMT.not_subset))
  | 1, S, M, T, hSM, hMT, hd, h₁₂ => by
    have hne := Finset.sdiff_nonempty.mpr hMT.not_subset; let a := (T \ M).min' hne
    have ha := Finset.min'_mem _ hne; have haT := (Finset.mem_sdiff.mp ha).1
    obtain ⟨_, hTa, hs, hcov⟩ := card_sdiff_one_props hMT ha hd
    have hSM' : S ⊂ T.erase a := hTa.symm ▸ hSM; have h12' := pcConsSort haT hSM'
    have hspan : F.spanOfStrict hMT ≫ F.spanOfStrict hSM =
        F.edgeSpan (ec haT) ≫ F.spanOfStrict hSM' := by
      rw [F.spanOfStrict_covBy hcov]
      exact edgeSpan_comp_spanOfStrict_congr F hTa.symm hcov (ec haT) hSM hSM'
    rw [F.compSpanIso_of_card_one hSM hMT hd haT hTa.symm hSM' hspan]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc]
    rw [reassoc_of% (compSpanIso_one_app F ha hSM hMT hd hTa hs hcov h₁₂ h12')]
    have hL12 : (T \ M).sort (· ≤ ·) ++ (M \ S).sort (· ≤ ·) =
        a :: ((T.erase a) \ S).sort (· ≤ ·) := by
      rw [hs, List.singleton_append]; congr 1
      exact congrArg (fun X ↦ (X \ S).sort (· ≤ ·)) hTa.symm
    have hfin := SwapReachable.trans (SwapReachable.congr hL12 h₁₂ h12')
      (consSpanIso_swIso F #(T \ S) haT hSM' rfl h12')
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hfin ⊢; exact hfin
  | d + 2, S, M, T, hSM, hMT, hd, h₁₂ => by
    have hne := Finset.sdiff_nonempty.mpr hMT.not_subset; let a := (T \ M).min' hne
    have ha := Finset.min'_mem _ hne; have haT := (Finset.mem_sdiff.mp ha).1
    have hMT' := ssubset_erase_mem hMT ha (by omega)
    have hcard' : #((T.erase a) \ M) = d + 1 := by rw [card_sdiff_erase_mem ha, hd]; rfl
    have hsplit := F.spanOfStrict_eq_cons_of_min' hMT (by omega) rfl haT hMT'
    have hsort : (T \ M).sort (· ≤ ·) = a :: ((T.erase a) \ M).sort (· ≤ ·) := by
      rw [sort_eq_cons_min' hne, sdiff_erase_comm (Finset.mem_sdiff.mp ha).2]
    have hP1 : CubePathCond T M (a :: ((T.erase a) \ M).sort (· ≤ ·)) :=
      hsort ▸ CubePathCond.cube hMT.le
    have hCRHS := (pathSpanAt_cons (F := F) hP1).symm.trans
      (pathSpanAt_congr hsort.symm hP1 (CubePathCond.cube hMT.le))
    have h12a : CubePathCond T S
        (a :: (((T.erase a) \ M).sort (· ≤ ·) ++ (M \ S).sort (· ≤ ·))) := by
      simpa only [hsort, List.cons_append] using h₁₂
    have h12mid := pcConsSort haT (hSM.trans hMT')
    have hComb := SwapReachable.trans (SwapReachable.congr (by rw [hsort]; rfl) h₁₂ h12a)
      (SwapReachable.trans (SwapReachable.whiskerLeft_edge F a (ec haT) h12a h12mid
        (compSpanIso_swIso F (d + 1) hSM hMT' hcard' h12a.tail))
        (consSpanIso_swIso F #(T \ S) haT (hSM.trans hMT') rfl h12mid))
    rw [F.compSpanIso_of_card_ge_two hSM hMT (by omega) rfl haT hMT' hsplit]
    simp only [Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, Category.assoc]
    rw [pathAppendIso_inv_congr_left F hsort (CubePathCond.cube hMT.le) hP1
        (CubePathCond.cube hSM.le) h₁₂ h12a,
      spanToCube_cons F hMT (by omega) rfl haT hMT' hsplit hCRHS]
    simp only [Iso.trans_inv, eqToIso.inv, whiskerLeftIso_inv, Category.assoc]
    rw [reassoc_of% (by simp only [← comp_whiskerRight, Category.assoc, eqToHom_trans_assoc] :
      eqToHom (pathSpanAt_congr hsort.symm hP1 (CubePathCond.cube hMT.le)) ▷ _ ≫
        ((eqToHom hCRHS.symm ≫ F.edgeSpan (ec haT) ◁ (spanToCube F hMT').inv) ≫
          eqToHom hsplit.symm) ▷ _ =
      (eqToHom (pathSpanAt_cons hP1) ≫ F.edgeSpan (ec haT) ◁ (spanToCube F hMT').inv ≫
        eqToHom hsplit.symm) ▷ _),
      reassoc_of% (pathAppendIso_inv_cons_conj F haT hP1 (CubePathCond.cube hSM.le) h12a hsplit
        (spanToCube F hMT') (spanToCube F hSM))]
    simp only [whiskerLeft_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] at hComb ⊢
    rw [reassoc_of% (whiskerLeft_comp (F.edgeSpan (ec haT))
      (spanToCube F (hSM.trans hMT')).hom (spanToCube F (hSM.trans hMT')).inv).symm,
      Iso.hom_inv_id, whiskerLeft_id, Category.id_comp] at hComb; exact hComb

private lemma compSpanIso_eq_cubeCompIso {n : ℕ} (F : BCF n) (hF : F.IsThreeCubeCoherent)
    {S M T : FS n} (hSM : S ⊂ M) (hMT : M ⊂ T) :
    (spanToCube F hMT).inv ▷ cubeSpan F hSM.le ≫ F.spanOfStrict hMT ◁ (spanToCube F hSM).inv ≫
      (F.compSpanIso hSM hMT).hom ≫ (spanToCube F (hSM.trans hMT)).hom =
      (cubeCompIso F hSM.le hMT.le).hom := by
  let L₁ := (T \ M).sort (· ≤ ·); let L₂ := (M \ S).sort (· ≤ ·)
  let h₁₂ := CubePathCond.append (CubePathCond.cube hMT.le) (CubePathCond.cube hSM.le)
  exact (cancel_epi (pathAppendIso F L₁ L₂ (CubePathCond.cube hMT.le) (CubePathCond.cube hSM.le)
      h₁₂).inv).mp
    (SwapReachable.eq_of_isThreeCubeCoherent hF
      (compSpanIso_swIso F #(T \ M) hSM hMT rfl h₁₂)
      (SwapReachable.cubeCompIso_comp F hSM.le hMT.le))

private lemma pentagon_of_conj {C : Type*} [Bicategory C] {a b c d : C}
    {f₁ g₁ : a ⟶ b} {f₂ g₂ : b ⟶ c} {f₃ g₃ : c ⟶ d} {f₁₂ g₁₂ : a ⟶ c} {f₂₃ g₂₃ : b ⟶ d}
    {f₁₂₃ g₁₂₃ : a ⟶ d} (ι₁ : f₁ ≅ g₁) (ι₂ : f₂ ≅ g₂) (ι₃ : f₃ ≅ g₃) (ι₁₂ : f₁₂ ≅ g₁₂)
    (ι₂₃ : f₂₃ ≅ g₂₃) (ι₁₂₃ : f₁₂₃ ≅ g₁₂₃) {c₁₂ : f₁ ≫ f₂ ⟶ f₁₂} {c₂₃ : f₂ ≫ f₃ ⟶ f₂₃}
    {c₁_₂₃ : f₁ ≫ f₂₃ ⟶ f₁₂₃} {c₁₂_₃ : f₁₂ ≫ f₃ ⟶ f₁₂₃}
    (hd : (α_ g₁ g₂ g₃).hom ≫ g₁ ◁ (ι₂.inv ▷ g₃ ≫ f₂ ◁ ι₃.inv ≫ c₂₃ ≫ ι₂₃.hom) ≫
      ι₁.inv ▷ g₂₃ ≫ f₁ ◁ ι₂₃.inv ≫ c₁_₂₃ ≫ ι₁₂₃.hom =
      (ι₁.inv ▷ g₂ ≫ f₁ ◁ ι₂.inv ≫ c₁₂ ≫ ι₁₂.hom) ▷ g₃ ≫
      ι₁₂.inv ▷ g₃ ≫ f₁₂ ◁ ι₃.inv ≫ c₁₂_₃ ≫ ι₁₂₃.hom) :
    (α_ f₁ f₂ f₃).hom ≫ f₁ ◁ c₂₃ ≫ c₁_₂₃ = c₁₂ ▷ f₃ ≫ c₁₂_₃ := by
  rw [reassoc_of% (whisker_exchange ι₁.inv _)] at hd
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc] at hd
  rw [reassoc_of% (whiskerLeft_comp f₁ ι₂₃.hom ι₂₃.inv).symm, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, reassoc_of% (associator_naturality_left ι₁.inv g₂ g₃).symm,
    reassoc_of% (associator_naturality_middle f₁ ι₂.inv g₃).symm,
    reassoc_of% (associator_naturality_right f₁ f₂ ι₃.inv).symm,
    reassoc_of% (comp_whiskerRight ι₁₂.hom ι₁₂.inv g₃).symm, Iso.hom_inv_id, id_whiskerRight,
    Category.id_comp, reassoc_of% (whisker_exchange c₁₂ ι₃.inv).symm] at hd
  simp only [← Category.assoc] at hd
  have h1 := (cancel_mono ι₁₂₃.hom).mp hd
  simp only [Category.assoc] at h1
  exact (cancel_epi ((f₁ ≫ f₂) ◁ ι₃.inv)).mp
    ((cancel_epi ((f₁ ◁ ι₂.inv) ▷ g₃)).mp ((cancel_epi ((ι₁.inv ▷ g₂) ▷ g₃)).mp h1))

/-- Cocycle pentagon for `BurnsideCubeFunctor.compSpanIso`: when `F.IsThreeCubeCoherent`, the two
ways to reassociate and compose three canonical strict-inclusion spans `S ⊂ M ⊂ L ⊂ T` coincide. -/
theorem BurnsideCubeFunctor.compSpanIso_assoc {n : ℕ} (F : BurnsideCubeFunctor n)
    (hF : F.IsThreeCubeCoherent) {S M L T : Finset (Fin n)}
    (hSM : S ⊂ M) (hML : M ⊂ L) (hLT : L ⊂ T) :
    (α_ (F.spanOfStrict hLT) (F.spanOfStrict hML) (F.spanOfStrict hSM)).hom ≫
        F.spanOfStrict hLT ◁ (F.compSpanIso hSM hML).hom ≫
        (F.compSpanIso (hSM.trans hML) hLT).hom =
      (F.compSpanIso hML hLT).hom ▷ F.spanOfStrict hSM ≫
        (F.compSpanIso hSM (hML.trans hLT)).hom := by
  have hd := cubeCompIso_assoc F hF hSM.le hML.le hLT.le
  rw [← compSpanIso_eq_cubeCompIso F hF hML hLT, ← compSpanIso_eq_cubeCompIso F hF hSM hML,
    ← compSpanIso_eq_cubeCompIso F hF (hSM.trans hML) hLT,
    ← compSpanIso_eq_cubeCompIso F hF hSM (hML.trans hLT)] at hd
  exact pentagon_of_conj (spanToCube F hLT) (spanToCube F hML) (spanToCube F hSM)
    (spanToCube F (hML.trans hLT)) (spanToCube F (hSM.trans hML))
    (spanToCube F (hSM.trans (hML.trans hLT))) hd

/-! ### Constant-`Bool` Burnside Cube Functor and Coherence Witness -/

/-- Constant `Bool`-valued Burnside cube functor on `CubePoset n`. -/
@[expose] def constBoolCubeFunctor (n : ℕ) : BurnsideCubeFunctor n where
  obj _ := BurnsideTwoCat.mk Bool; edgeSpan _ := 𝟙 _; faceIso _ _ _ _ := Iso.refl _
  faceIso_refl _ _ := rfl; faceIso_symm _ _ _ _ := Iso.refl_symm _

/-- `constBoolCubeFunctor n` satisfies `3`-cube hexagon coherence for every `n : ℕ`. -/
theorem constBoolCubeFunctor_isThreeCubeCoherent (n : ℕ) :
    (constBoolCubeFunctor n).IsThreeCubeCoherent := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply Iso.ext; apply burnsideSpan_hom_ext; intro ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩; rfl

example {S M L T : Finset (Fin 3)} (hSM : S ⊂ M) (hML : M ⊂ L) (hLT : L ⊂ T) :
    (α_ ((constBoolCubeFunctor 3).spanOfStrict hLT) ((constBoolCubeFunctor 3).spanOfStrict hML)
        ((constBoolCubeFunctor 3).spanOfStrict hSM)).hom ≫
        (constBoolCubeFunctor 3).spanOfStrict hLT ◁
          ((constBoolCubeFunctor 3).compSpanIso hSM hML).hom ≫
        ((constBoolCubeFunctor 3).compSpanIso (hSM.trans hML) hLT).hom =
      ((constBoolCubeFunctor 3).compSpanIso hML hLT).hom ▷
        (constBoolCubeFunctor 3).spanOfStrict hSM ≫
        ((constBoolCubeFunctor 3).compSpanIso hSM (hML.trans hLT)).hom :=
  BurnsideCubeFunctor.compSpanIso_assoc _ (constBoolCubeFunctor_isThreeCubeCoherent 3) hSM hML hLT

end PaperLib.KhovanovHomotopy

end
